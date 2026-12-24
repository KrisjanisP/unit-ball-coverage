#include <gmpxx.h>

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <numeric>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using Int = mpz_class;
using Vec = std::array<Int, 3>;
using Index = std::size_t;
using Label = std::int64_t;

struct Row {
    Label label;
    Vec point;
};

struct Input {
    Int radius;
    Vec seed;
    std::vector<Row> rows;
};

struct Options {
    bool normal = true;
    bool filter = true;
    bool missed_only = true;
    bool use_union = false;
    bool profile = false;
};

Vec difference(const Vec& a, const Vec& b) {
    return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

Int dot(const Vec& a, const Vec& b) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

Vec cross(const Vec& a, const Vec& b) {
    return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0]};
}

// GMP expressions are evaluated into concrete Ints before they are stored or returned.
int sign_one(const Int& a, const Int& b, const Int& q) {
    const int sa = sgn(a);
    const int sb = sgn(b);
    if (sb == 0 || q == 0) return sa;
    if (sa == 0 || sa == sb) return sb;
    const Int squared_difference = a * a - b * b * q;
    return sa * sgn(squared_difference);
}

int sign_two(const Int& a, const Int& b, const Int& u, const Int& c, const Int& v) {
    if (c == 0 || v == 0) return sign_one(a, b, u);
    if (b == 0 || u == 0) return sign_one(a, c, v);
    if (u == v) return sign_one(a, b + c, u);

    const int left = sign_one(a, b, u);
    const int right = sgn(c);
    if (left == 0 || left == right) return right;
    // Opposite signs: compare the squared magnitudes, keeping the sign of the left.
    const Int rational = a * a + b * b * u - c * c * v;
    const Int radical = 2 * a * b;
    return left * sign_one(rational, radical, u);
}

struct Centre {
    Int d = 1;
    Vec a{};
    Vec b{};
    Int q = 0;
};

struct Candidate {
    Int g;
    Vec j;
    Vec h;
    Int q;
    std::array<Index, 3> support;  // Indices into the original input.
    Index arity;
};

struct Distance {
    Int a;
    Int b;
    Int q;
    Int d;
};

Distance distance_to_seed(const Candidate& p, const Vec& z, const Int& base) {
    return {p.g * base - dot(p.j, z), -dot(p.h, z), p.q, p.g};
}

bool closer(const Distance& a, const Distance& b) {
    return sign_two(a.a * b.d - b.a * a.d, a.b * b.d, a.q, -b.b * a.d, b.q) < 0;
}

struct Best {
    Candidate candidate;
    Distance distance;
};

struct Stats {
    Int anchors = 0;          // Anchor neighbourhood scans started.
    Int pairs = 0;            // Later, noncoincident neighbours entering pair analysis.
    Int triples = 0;          // Later independent, tight-feasible thirds reached, before root tests.
    Int normal_rejected = 0;  // Non-tied Q>0 triple roots rejected by the normal test.
    Int scored = 0;           // Nonseed scores started after count/distance bounds, even if cut short.
    Int updates = 0;          // Incumbent improvements, or bucket insertions/improvements in profile.
};

struct Witness {
    Index count;
    Centre centre;
    std::vector<Label> support;
};

struct Result {
    Index seed_count = 0;
    Index rows = 0;
    std::vector<Witness> solutions;  // One optimum, or the seed and increasing breakpoints.
    std::vector<Label> hits;         // Only for the single optimum.
    Stats stats;
};

constexpr unsigned filter_bits = 24;
constexpr std::int64_t filter_w = std::int64_t{1} << filter_bits;
constexpr std::int64_t filter_hit = (filter_w - 5) * (filter_w - 5);
constexpr std::int64_t filter_miss = (filter_w + 5) * (filter_w + 5);
using FilterVec = std::array<std::int64_t, 3>;

std::int64_t floor_component(const Int& numerator, const Int& denominator, long limit) {
    Int quotient;
    mpz_fdiv_q(quotient.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
    if (quotient < -limit || quotient > limit) {
        throw std::logic_error("anchor filter coordinate out of range");
    }
    return quotient.get_si();
}

FilterVec filtered_candidate(const Candidate& p, const Int& radius) {
    const Int scaled_q = p.q << (2 * filter_bits);
    Int root;
    mpz_sqrt(root.get_mpz_t(), scaled_q.get_mpz_t());
    const Int denominator = 2 * p.g * radius;
    FilterVec v{};
    for (Index k = 0; k < v.size(); ++k) {
        v[k] = floor_component((p.j[k] << filter_bits) + p.h[k] * root,
                               denominator, filter_w + 2);
    }
    return v;
}

FilterVec filtered_neighbour(const Vec& w, const Int& radius) {
    FilterVec v{};
    for (Index k = 0; k < v.size(); ++k) {
        v[k] = floor_component(w[k] << filter_bits, radius, 2 * filter_w);
    }
    return v;
}

struct Neighbour {
    Index position;  // Position in the missed-first traversal, not the original input.
    Vec w;
    Int squared;
    std::optional<FilterVec> filter;
};

struct Third {
    Index neighbour;  // Index into the current anchor neighbourhood.
    Int c;
    Int g;
    Int q;
};

struct PairWork {
    Index always = 0;
    std::vector<Index> undecided;
    std::vector<Third> thirds;

    void clear() {
        always = 0;
        undecided.clear();
        thirds.clear();
    }

    Index bound() const { return always + undecided.size(); }
};

// Only the recursion path is live. Each of the fixed three sorting levels
// holds at most one copy of the input indices.
void collect_union(const Input& input, std::vector<Index> rows, Index axis, Index seed_count,
                   const Int& twice, const Int& four, std::vector<unsigned char>& keep) {
    if (rows.size() <= seed_count) return;
    if (axis == 3) {
        for (Index row : rows) keep[row] = 1;
        return;
    }
    const auto coord = [&](Index row) -> const Int& { return input.rows[row].point[axis]; };
    std::stable_sort(rows.begin(), rows.end(),
                     [&](Index a, Index b) { return coord(a) < coord(b); });
    Index end = 0;
    for (Index start = 0; start < rows.size();) {
        const Int through = coord(rows[start]) + four;
        const Int resume_after = coord(rows[start]) + twice;
        while (end < rows.size() && coord(rows[end]) <= through) ++end;
        if (end - start > seed_count) {
            collect_union(input, {rows.begin() + start, rows.begin() + end}, axis + 1,
                          seed_count, twice, four, keep);
        }
        do {
            ++start;
        } while (start < rows.size() && coord(rows[start]) <= resume_after);
    }
}

class Solver {
public:
    Solver(const Input& input, Options options)
        : input_(input),
          options_(options),
          radius2_(input.radius * input.radius),
          cutoff_(2 * input.radius),
          cutoff2_(4 * radius2_) {}

    Result run() {
        seed_hits_.reserve(input_.rows.size());
        for (const Row& row : input_.rows) {
            const Vec z = difference(input_.seed, row.point);
            const bool hit = dot(z, z) <= radius2_;
            seed_hits_.push_back(hit);
            seed_count_ += hit;
        }
        best_count_ = seed_count_;
        if (seed_count_ < input_.rows.size()) {
            select_rows();
            if (!order_.empty()) {
                if (options_.profile) buckets_.resize(input_.rows.size() + 1);
                search();
            }
        }

        Result result;
        result.seed_count = seed_count_;
        result.rows = seed_count_ == input_.rows.size() && !options_.use_union
                          ? input_.rows.size()
                          : order_.size();
        result.stats = std::move(stats_);
        if (options_.profile) {
            build_frontier(result.solutions);
        } else {
            result.solutions.push_back(reconstruct(best_count_, best_ ? &*best_ : nullptr,
                                                   &result.hits));
        }
        return result;
    }

private:
    const Input& input_;
    const Options options_;
    const Int radius2_;
    const Int cutoff_;
    const Int cutoff2_;

    std::vector<unsigned char> seed_hits_;
    std::vector<Index> order_;
    std::vector<Index> by_x_;
    std::vector<Neighbour> neighbours_;
    PairWork pair_work_;
    Index seed_count_ = 0;
    // Profile keeps these at (seed_count_, nullopt) throughout the search. All
    // shared bounds therefore require strictly more hits than the seed, and
    // neither the sphere nor the pair distance bound can fire.
    Index best_count_ = 0;
    std::optional<Best> best_;
    std::vector<std::optional<Best>> buckets_;
    Stats stats_;

    const Vec& point_at(Index position) const { return input_.rows[order_[position]].point; }

    void select_rows() {
        order_.resize(input_.rows.size());
        std::iota(order_.begin(), order_.end(), Index{0});
        if (options_.use_union) {
            std::vector<unsigned char> keep(order_.size(), 0);
            collect_union(input_, order_, 0, seed_count_, cutoff_, 2 * cutoff_, keep);
            order_.erase(std::remove_if(order_.begin(), order_.end(),
                                        [&](Index row) { return !keep[row]; }),
                         order_.end());
        }
        std::stable_partition(order_.begin(), order_.end(),
                              [&](Index row) { return !seed_hits_[row]; });
    }

    bool count_can_compete(Index bound) const {
        return bound > best_count_ || (bound == best_count_ && best_.has_value());
    }

    void search() {
        by_x_.resize(order_.size());
        std::iota(by_x_.begin(), by_x_.end(), Index{0});
        std::sort(by_x_.begin(), by_x_.end(),
                  [&](Index a, Index b) { return point_at(a)[0] < point_at(b)[0]; });
        for (Index i = 0; i < order_.size(); ++i) {
            const bool seed_hit = seed_hits_[order_[i]];
            if (options_.missed_only && seed_hit) break;
            visit_anchor(i, seed_hit);
        }
    }

    void form_neighbourhood(Index i) {
        neighbours_.clear();
        const Vec& anchor = point_at(i);
        const Int low = anchor[0] - cutoff_;
        const Int high = anchor[0] + cutoff_;
        auto it = std::lower_bound(by_x_.begin(), by_x_.end(), low,
                                   [&](Index p, const Int& x) { return point_at(p)[0] < x; });
        for (; it != by_x_.end() && point_at(*it)[0] <= high; ++it) {
            Vec w = difference(point_at(*it), anchor);
            Int squared = dot(w, w);
            if (squared <= cutoff2_) {
                neighbours_.push_back({*it, std::move(w), std::move(squared), std::nullopt});
            }
        }
        std::sort(neighbours_.begin(), neighbours_.end(), [](const Neighbour& a, const Neighbour& b) {
            return a.position < b.position;
        });
    }

    void visit_anchor(Index i, bool seed_hit) {
        ++stats_.anchors;
        form_neighbourhood(i);
        const Index bound = neighbours_.size();
        if (!count_can_compete(bound)) return;

        const Vec z = difference(input_.seed, point_at(i));
        const Int z2 = dot(z, z);
        const Int base = radius2_ + z2;
        if (!seed_hit) {
            const Candidate one{z2, {}, z, cutoff2_ * z2, {order_[i], 0, 0}, 1};
            score(one, z, base, nullptr);
        }

        bool checked_sphere_bound = false;
        for (const Neighbour& j : neighbours_) {
            if (j.position <= i || j.squared == 0) continue;
            if (!count_can_compete(bound)) break;
            if (bound == best_count_ && !checked_sphere_bound) {
                // Every remaining mark is on this sphere, even for an anchor hit by the seed.
                const Distance sphere_min{base, -cutoff_, z2, 1};
                if (!closer(sphere_min, best_->distance)) break;
                checked_sphere_bound = true;
            }
            visit_pair(i, j, z, base);
        }
    }

    bool analyze_pair(const Neighbour& j, const Int& slack) {
        const Int& A = j.squared;
        pair_work_.clear();
        for (Index k = 0; k < neighbours_.size(); ++k) {
            const Index bound = pair_work_.bound() + (neighbours_.size() - k);
            if (!count_can_compete(bound)) return false;
            const Neighbour& h = neighbours_[k];
            if (&h == &j || h.squared == 0) {
                ++pair_work_.always;
                continue;
            }
            const Int& B = h.squared;
            Int C = dot(j.w, h.w);
            const Int d = B - C;
            if (A - C + d > cutoff2_) continue;  // Outside the second neighbourhood.

            Int g = A * B - C * C;
            Int q = slack * g - A * d * d;
            if (d > 0 && q < 0) continue;
            if (d <= 0 && q <= 0) {
                ++pair_work_.always;
            } else {
                pair_work_.undecided.push_back(k);
            }
            // Tightness includes equality even if this label is already counted as always hit.
            if (h.position > j.position && g > 0 && q >= 0) {
                pair_work_.thirds.push_back({k, std::move(C), std::move(g), std::move(q)});
            }
        }
        return count_can_compete(pair_work_.bound());
    }

    void visit_pair(Index i, const Neighbour& j, const Vec& z, const Int& base) {
        ++stats_.pairs;
        const Int& A = j.squared;
        const Int slack = cutoff2_ - A;
        if (!analyze_pair(j, slack)) return;

        const Int az = dot(j.w, z);
        Vec h;
        for (Index k = 0; k < h.size(); ++k) h[k] = A * z[k] - az * j.w[k];
        Int g = dot(h, h);
        if (g != 0 || slack == 0) {
            if (g == 0) {
                h = {1, 0, 0};
                g = 1;
            }
            Vec offset;
            for (Index k = 0; k < offset.size(); ++k) offset[k] = g * j.w[k];
            const Candidate two{g, std::move(offset), std::move(h), slack * g,
                                {order_[i], order_[j.position], 0}, 2};
            score(two, z, base, &pair_work_);
            if (pair_work_.thirds.empty() || !count_can_compete(pair_work_.bound())) return;
            // The nearest point on the pair locus lower-bounds every triple on it.
            if (pair_work_.bound() == best_count_ &&
                !closer(distance_to_seed(two, z, base), best_->distance)) return;
        }
        // An axis-tied pair without its own menu point can still generate triples.
        for (const Third& third : pair_work_.thirds) {
            visit_triple(i, j, third, z, az, base);
        }
    }

    void visit_triple(Index i, const Neighbour& j, const Third& t, const Vec& z, const Int& az,
                      const Int& base) {
        ++stats_.triples;
        const Neighbour& k = neighbours_[t.neighbour];
        const Int& A = j.squared;
        const Int& B = k.squared;
        Vec h = cross(j.w, k.w);
        Int p = dot(z, h);
        if (p < 0) {
            for (Int& component : h) component = -component;
            p = -p;
        }
        if (t.q > 0 && p == 0) return;

        const Int u = B * (A - t.c);
        const Int v = A * (B - t.c);
        if (options_.normal && t.q > 0) {
            const Int vz = dot(k.w, z);
            const Int zj = B * az - t.c * vz;
            const Int zk = A * vz - t.c * az;
            if (sign_one(p * u, -zj, t.q) < 0 || sign_one(p * v, -zk, t.q) < 0 ||
                sign_one(p * (2 * t.g - u - v), zj + zk - t.g, t.q) < 0) {
                ++stats_.normal_rejected;
                return;
            }
        }
        Vec offset;
        for (Index c = 0; c < offset.size(); ++c) offset[c] = u * j.w[c] + v * k.w[c];
        const Candidate three{t.g, std::move(offset), std::move(h), t.q,
                              {order_[i], order_[j.position], order_[k.position]}, 3};
        score(three, z, base, &pair_work_);
    }

    bool hits(const Candidate& p, Neighbour& neighbour, std::optional<FilterVec>& centre_filter) {
        if (neighbour.squared == 0) return true;
        if (options_.filter) {
            if (!centre_filter) centre_filter = filtered_candidate(p, input_.radius);
            if (!neighbour.filter) neighbour.filter = filtered_neighbour(neighbour.w, input_.radius);
            std::int64_t d = 0;
            for (Index c = 0; c < centre_filter->size(); ++c) {
                // Bounds checked at conversion: |delta| <= 3W+2, and the sum fits int64_t.
                const std::int64_t delta = (*centre_filter)[c] - (*neighbour.filter)[c];
                d += delta * delta;
            }
            if (d <= filter_hit) return true;
            if (d > filter_miss) return false;
        }
        const Int rational = dot(p.j, neighbour.w) - p.g * neighbour.squared;
        return p.q == 0 ? rational >= 0 : sign_one(rational, dot(p.h, neighbour.w), p.q) >= 0;
    }

    void score(const Candidate& p, const Vec& z, const Int& base, const PairWork* pair) {
        Index count = pair ? pair->always : 0;
        const Index total = pair ? pair->undecided.size() : neighbours_.size();
        std::optional<Distance> distance;
        const auto candidate_distance = [&]() -> const Distance& {
            if (!distance) distance = distance_to_seed(p, z, base);
            return *distance;
        };
        std::optional<bool> wins_tie;
        const auto can_win = [&](Index upper) {
            if (upper != best_count_) return upper > best_count_;
            if (!wins_tie) {
                wins_tie = best_ && closer(candidate_distance(), best_->distance);
            }
            return *wins_tie;
        };
        if (!can_win(count + total)) return;

        ++stats_.scored;
        std::optional<FilterVec> centre_filter;
        for (Index k = 0; k < total; ++k) {
            const Index h = pair ? pair->undecided[k] : k;
            count += hits(p, neighbours_[h], centre_filter);
            if (!can_win(count + (total - k - 1))) return;
        }
        if (options_.profile) {
            // Only consult the exact-score bucket after evaluating every hit.
            // A score above seed_count_ has all its hits in the selected union.
            auto& bucket = buckets_[count];
            if (bucket && !closer(candidate_distance(), bucket->distance)) return;
            bucket = Best{p, candidate_distance()};
        } else {
            best_ = Best{p, candidate_distance()};
            best_count_ = count;
        }
        ++stats_.updates;
    }

    Witness reconstruct(Index count, const Best* best, std::vector<Label>* labels = nullptr) const {
        Witness result{count, {}, {}};
        Centre& out = result.centre;
        if (best) {
            const Candidate& p = best->candidate;
            const Vec& anchor = input_.rows[p.support[0]].point;
            out.d = 2 * p.g;
            out.b = p.h;
            out.q = p.q;
            for (Index k = 0; k < out.a.size(); ++k) out.a[k] = out.d * anchor[k] + p.j[k];
            for (Index k = 0; k < p.arity; ++k) result.support.push_back(input_.rows[p.support[k]].label);
        } else {
            out.a = input_.seed;
        }

        const Int base = out.d * out.d * radius2_ - dot(out.b, out.b) * out.q;
        if (labels) labels->reserve(count);
        Index verified = 0;
        for (const Row& row : input_.rows) {
            Vec delta;
            for (Index k = 0; k < delta.size(); ++k) delta[k] = out.a[k] - out.d * row.point[k];
            const Int rational = base - dot(delta, delta);
            const bool hit = out.q == 0 ? rational >= 0
                                       : sign_one(rational, -2 * dot(delta, out.b), out.q) >= 0;
            if (hit) {
                ++verified;
                if (labels) labels->push_back(row.label);
            }
        }
        if (verified != count) {
            throw std::logic_error("search count differs from final exact rescan");
        }
        return result;
    }

    void build_frontier(std::vector<Witness>& frontier) const {
        // A tie with a higher score is dominated: retain strict suffix minima.
        const Distance* nearest = nullptr;
        for (Index end = buckets_.size(); end > seed_count_ + 1; --end) {
            const Index count = end - 1;
            const auto& bucket = buckets_[count];
            if (!bucket || (nearest && !closer(bucket->distance, *nearest))) continue;
            nearest = &bucket->distance;
            frontier.push_back(reconstruct(count, &*bucket));
        }
        frontier.push_back(reconstruct(seed_count_, nullptr));
        std::reverse(frontier.begin(), frontier.end());
    }
};

bool is_decimal(std::string_view token) {
    if (!token.empty() && (token.front() == '-' || token.front() == '+')) token.remove_prefix(1);
    return !token.empty() && std::all_of(token.begin(), token.end(),
                                        [](char c) { return c >= '0' && c <= '9'; });
}

template <typename Number>
Number bounded_integer(const std::string& token, const char* field) {
    if (!is_decimal(token)) throw std::runtime_error(std::string("invalid ") + field);
    const char* begin = token.data() + (token.front() == '+');
    const char* end = token.data() + token.size();
    Number value{};
    const auto parsed = std::from_chars(begin, end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end) {
        throw std::runtime_error(std::string("out-of-range ") + field);
    }
    return value;
}

Int geometric_integer(const std::string& token) {
    if (!is_decimal(token)) throw std::runtime_error("invalid geometric integer");
    Int value;
    const char* start = token.c_str() + (token.front() == '+');
    if (mpz_set_str(value.get_mpz_t(), start, 10) != 0) {
        throw std::runtime_error("invalid geometric integer");
    }
    return value;
}

template <Index N>
std::array<std::string, N> read_fields(const std::string& line, const char* context) {
    std::istringstream stream(line);
    std::array<std::string, N> fields;
    for (std::string& field : fields) {
        if (!(stream >> field)) throw std::runtime_error(std::string("incomplete ") + context);
    }
    std::string extra;
    if (stream >> extra) throw std::runtime_error(std::string("extra field in ") + context);
    return fields;
}

std::optional<Input> read_case(std::istream& stream) {
    std::string line;
    do {
        if (!std::getline(stream, line)) {
            if (stream.eof() && !stream.bad()) return std::nullopt;
            throw std::runtime_error("input read failed");
        }
    } while (line.find_first_not_of(" \t\r\n\v\f") == std::string::npos);

    const auto header = read_fields<5>(line, "case header");
    const int n = bounded_integer<int>(header[0], "row count");
    if (n < 0) throw std::runtime_error("negative row count");
    Input input{geometric_integer(header[1]),
                {geometric_integer(header[2]), geometric_integer(header[3]),
                 geometric_integer(header[4])},
                {}};
    if (input.radius <= 0) throw std::runtime_error("nonpositive radius");
    std::vector<Label> labels;
    for (int i = 0; i < n; ++i) {
        if (!std::getline(stream, line)) throw std::runtime_error("incomplete case rows");
        const auto fields = read_fields<4>(line, "row");
        const Label label = bounded_integer<Label>(fields[0], "label");
        input.rows.push_back({label, {geometric_integer(fields[1]), geometric_integer(fields[2]),
                                      geometric_integer(fields[3])}});
        labels.push_back(label);
    }
    std::sort(labels.begin(), labels.end());
    if (std::adjacent_find(labels.begin(), labels.end()) != labels.end()) {
        throw std::runtime_error("repeated label");
    }
    return input;
}

Options parse_options(int argc, char** argv) {
    Options options;
    for (int i = 1; i < argc; ++i) {
        const std::string_view option(argv[i]);
        if (option == "--no-normal") options.normal = false;
        else if (option == "--no-filter") options.filter = false;
        else if (option == "--no-miss") options.missed_only = false;
        else if (option == "--union") options.use_union = true;
        else if (option == "--profile") options.profile = true;
        else throw std::runtime_error("unknown option: " + std::string(option));
    }
    return options;
}

timespec sample_clock(clockid_t clock) {
    timespec stamp{};
    if (clock_gettime(clock, &stamp) != 0) throw std::runtime_error("clock_gettime failed");
    return stamp;
}

Int elapsed_ns(const timespec& start, const timespec& end) {
    const Int seconds = Int(end.tv_sec) - Int(start.tv_sec);
    return seconds * 1000000000L + end.tv_nsec - start.tv_nsec;
}

void write_labels(std::ostream& out, const std::vector<Label>& labels) {
    out << '[';
    for (Index i = 0; i < labels.size(); ++i) {
        if (i != 0) out << ',';
        out << labels[i];
    }
    out << ']';
}

void write_vector(std::ostream& out, const Vec& v) {
    out << "[\"" << v[0] << "\",\"" << v[1] << "\",\"" << v[2] << "\"]";
}

void write_witness(std::ostream& out, const Witness& r) {
    out << ",\"support\":";
    write_labels(out, r.support);
    out << ",\"centre\":{\"d\":\"" << r.centre.d << "\",\"a\":";
    write_vector(out, r.centre.a);
    out << ",\"b\":";
    write_vector(out, r.centre.b);
    out << ",\"q\":\"" << r.centre.q << "\"}";
}

void write_result(const Result& r, bool profile, const Int& wall, const Int& cpu) {
    auto& out = std::cout;
    out << '{';
    if (!profile) {
        out << "\"count\":" << r.hits.size() << ",\"ids\":";
        write_labels(out, r.hits);
        out << ',';
    }
    out << "\"seed_count\":" << r.seed_count << ",\"rows\":" << r.rows;
    if (profile) {
        out << ",\"frontier\":[";
        for (Index i = 0; i < r.solutions.size(); ++i) {
            if (i != 0) out << ',';
            out << "{\"count\":" << r.solutions[i].count;
            write_witness(out, r.solutions[i]);
            out << '}';
        }
        out << ']';
    } else {
        write_witness(out, r.solutions.front());
    }
    out << ",\"stats\":{\"anchors\":" << r.stats.anchors
        << ",\"pairs\":" << r.stats.pairs << ",\"triples\":" << r.stats.triples
        << ",\"normal_rejected\":" << r.stats.normal_rejected << ",\"scored\":" << r.stats.scored
        << ",\"updates\":" << r.stats.updates << "},\"wall_ns\":" << wall
        << ",\"cpu_ns\":" << cpu << "}\n";
    if (!out) throw std::runtime_error("output write failed");
}

}  // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        const Options options = parse_options(argc, argv);
        while (const auto input = read_case(std::cin)) {
            const timespec wall_start = sample_clock(CLOCK_MONOTONIC);
            const timespec cpu_start = sample_clock(CLOCK_PROCESS_CPUTIME_ID);
            Solver solver(*input, options);
            const Result result = solver.run();
            const timespec cpu_end = sample_clock(CLOCK_PROCESS_CPUTIME_ID);
            const timespec wall_end = sample_clock(CLOCK_MONOTONIC);
            write_result(result, options.profile, elapsed_ns(wall_start, wall_end),
                         elapsed_ns(cpu_start, cpu_end));
        }
        std::cout.flush();
        if (!std::cout) throw std::runtime_error("output write failed");
    } catch (const std::exception& e) {
        std::cerr << "nearest: " << e.what() << '\n';
        return 1;
    }
}
