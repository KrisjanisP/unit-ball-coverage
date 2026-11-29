"""Combinatorial merge-reduce and contact-penalized net selection.

Labels must be distinct, hashable circle identifiers. catalogue(slots) returns
(U, V), each an iterable of nonnegative integer bit masks on positions in
slots. It must contain every trace of the two hereditary range families on
*every* supplied list, including repeated labels; extra masks are permitted.
The total number of masks, including duplicates, must be at most C*n**d.
The V family must include every contact neighbourhood. contact(x,y) must be a
Boolean symmetric zero-diagonal parent predicate. The oracle and predicate are
injected: no geometry or oracle construction is provided here.

The legacy two-family interface uses rational C >= 1 and integer d >= 0.
select_supports instead uses one overcatalogue with the logarithmic bound
2**log2_c * (n+1)**degree, never materializing the exponential constant.
In either interface rho > 1 is an integer.
For fixed C,d,rho, work is O(k polylog(k)) plus oracle/contact costs, with
potentially very large constants. Exact integer/rational arithmetic is used;
this is not a geometric bit-complexity bound. Direct paired_halve and
conditional_failure are exposed to audit arbitrary small supplied instances.
"""
from fractions import Fraction
from math import comb, isqrt
from functools import lru_cache

try:
    from .cutting_greedy_net import GreedyNet
except ImportError:
    from cutting_greedy_net import GreedyNet


def _masks(masks, n):
    masks = tuple(masks)
    if any(type(m) is not int or m < 0 or m >= 1 << n for m in masks):
        raise ValueError('traces must be nonnegative integer masks on the slots')
    return masks


def conditional_failure(n, mask, prefix):
    """Exact failure probability after choices 0/1 for consecutive pairs.

    Failure means absolute frequency error exceeds n**(-1/4); n is even.
    This function does not require the initial expectation to be below one.
    """
    if type(n) is not int or n <= 0 or n % 2:
        raise ValueError('n must be positive and even')
    mask, = _masks((mask,), n)
    prefix = tuple(prefix)
    if len(prefix) > n // 2 or any(type(x) is not int or x not in (0, 1) for x in prefix):
        raise ValueError('invalid pair choices')
    mixed = [i for i in range(n // 2)
             if ((mask >> (2*i)) & 1) != ((mask >> (2*i+1)) & 1)]
    fixed = sum((mask >> (2*i + prefix[i])) & 1 for i in mixed if i < len(prefix))
    remaining = sum(i >= len(prefix) for i in mixed)
    M = len(mixed)
    return Fraction(sum(comb(remaining, j) for j in range(remaining + 1)
                        if abs(2*(fixed+j)-M)**4 > n**3), 1 << remaining)


def paired_halve(slots, masks):
    """Deterministically retain one slot per pair, or reject an unsafe list.

    The sum of exact initial failure probabilities must be strictly below 1.
    Returns retained slots and the tuple of 0/1 pair choices.
    """
    slots = tuple(slots)
    n = len(slots)
    if not n or n % 2:
        raise ValueError('positive even number of slots required')
    masks = _masks(masks, n)
    def potential(p):
        return sum((conditional_failure(n, m, p) for m in masks), Fraction())
    if potential(()) >= 1:
        raise ValueError('initial halving failure expectation must be below one')
    prefix = ()
    for _ in range(n // 2):
        a, b = potential(prefix + (0,)), potential(prefix + (1,))
        prefix += (0 if a <= b else 1,)
    return tuple(slots[2*i+x] for i, x in enumerate(prefix)), prefix


def _power_two_at_least(x):
    x = (x.numerator + x.denominator - 1) // x.denominator
    return 1 << max(0, (x-1).bit_length())


def parameters(C, d, rho, height):
    """Return (eta, cutoff, root_limit, merge_capacity, sample_size).

    On dyadic n >= cutoff, 2*C*n**d*2**(-floor(sqrt(n))) < 1.
    The integer sqrt condition also ensures this bound decreases at each
    subsequent doubling. Since exp(-sqrt(n)) <= 2**(-floor(sqrt(n))),
    this is a sufficient Hoeffding union bound. Root geometric error is at
    most 6*root_limit**(-1/4) <= eta/2; merge error <= eta/2.
    Sample size uses C*root_limit**d*(1-1/(4*rho))**t < 1/4.
    """
    C = Fraction(C)
    if C < 1 or type(d) is not int or d < 0 or type(rho) is not int or rho <= 1 or type(height) is not int or height < 0:
        raise ValueError('require C>=1, integer d>=0, rho>1 and height>=0')
    eta = Fraction(1, 16*rho)
    cutoff = 2
    while isqrt(cutoff) < 4*(d+2) or 2*C*cutoff**d >= 2**isqrt(cutoff):
        cutoff *= 2
    root = max(cutoff, _power_two_at_least((12/eta)**4))
    cap = max(root, _power_two_at_least((2*height/eta)**4))
    bound = C * root**d
    q = Fraction(4*rho-1, 4*rho)
    hi = 1
    while 4*bound*q**hi >= 1:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo+hi)//2
        if 4*bound*q**mid < 1:
            hi = mid
        else:
            lo = mid
    return eta, cutoff, root, cap, hi


def _catalogue(catalogue, slots, C, d):
    U, V = catalogue(tuple(slots))
    U, V = _masks(U, len(slots)), _masks(V, len(slots))
    if len(U)+len(V) > C*len(slots)**d:
        raise ValueError('catalogue exceeds declared polynomial bound')
    return U, V


def compress(padded, catalogue, C, d, root_limit, capacity):
    """Merge-reduce a power-of-two padded sequence using both trace families."""
    padded = tuple(padded)
    n = len(padded)
    if not n or n & (n-1) or capacity < root_limit or root_limit < 1 or capacity & (capacity-1) or root_limit & (root_limit-1):
        raise ValueError('input size and positive capacities must be powers of two')
    def halve(slots):
        U, V = _catalogue(catalogue, slots, C, d)
        return paired_halve(slots, U+V)[0]
    def visit(start, size):
        if size == 1:
            return (padded[start],)
        left = visit(start, size//2)
        right = visit(start+size//2, size//2)
        merged = left+right
        return halve(merged) if len(merged) == 2*capacity else merged
    result = visit(0, n)
    while len(result) > root_limit:
        result = halve(result)
    return result


def heavy_net(slots, U, contact, rho, t):
    """Return draw indices and exact density; hit all U masks of mass >1/(4rho)."""
    slots = tuple(slots)
    if not slots or type(rho) is not int or rho <= 1:
        raise ValueError('nonempty slots and integer rho>1 required')
    U = _masks(U, len(slots))
    heavy = [tuple(bool(mask & (1 << i)) for i in range(len(slots)))
             for mask in U if 4*rho*mask.bit_count() > len(slots)]
    labels = set(slots)
    relation = {(x, y): contact(x, y) for x in labels for y in labels}
    net = GreedyNet(slots, heavy, relation, t)
    return net.select(), net.d


def select(circles, catalogue, contact, *, C, d, rho):
    """Return distinct selected circle labels, preserving first-draw order.

    Input circles are distinct; pad deterministically by duplicating a prefix.
    The draw-all fast path is used only when k <= the certified draw budget t.
    Empty input returns (); no geometry or catalogue is called on this path.
    """
    circles = tuple(circles)
    if len(set(circles)) != len(circles):
        raise ValueError('input labels must be distinct')
    k = len(circles)
    n = 1 << max(0, (k-1).bit_length()) if k else 1
    eta, cutoff, root, cap, t = parameters(C, d, rho, n.bit_length()-1)
    if k <= t:
        return circles
    padded = circles + circles[:n-k]
    sample = compress(padded, catalogue, Fraction(C), d, root, cap)
    U, _ = _catalogue(catalogue, sample, Fraction(C), d)
    draws, _ = heavy_net(sample, U, contact, rho, t)
    return tuple(dict.fromkeys(sample[i] for i in draws))


@lru_cache(maxsize=32)
def logarithmic_parameters(log2_c, degree, rho, height):
    """Parameters for at most 2**log2_c * (n+1)**degree traces.

    All constants are represented by integers of logarithmic size; neither
    2**log2_c nor a list of theoretical cutoff size is constructed. The
    dyadic cutoff satisfies the Hoeffding union bound at it and all larger
    dyadic lengths. The sample bound uses (1-1/(4*rho))**(4*rho) < 1/2.
    """
    if (type(log2_c) is not int or log2_c < 0 or
        type(degree) is not int or degree < 0 or
        type(rho) is not int or rho < 2 or
        type(height) is not int or height < 0):
        raise ValueError('log2_c, degree, height must be nonnegative integers; rho >= 2')
    cutoff = 2
    while (isqrt(cutoff) < 4*(degree+2) or
           isqrt(cutoff) <= 1+log2_c+degree*cutoff.bit_length()):
        cutoff <<= 1
    eta = Fraction(1, 16*rho)
    root = max(cutoff, _power_two_at_least((12/eta)**4))
    capacity = max(root, _power_two_at_least((2*height/eta)**4))
    # root+1 <= 2**root.bit_length(), including at root=1.
    trace_log_bound = log2_c + degree*root.bit_length()
    t = 4*rho*(trace_log_bound+3)
    return eta, cutoff, root, capacity, t


def compress_overcatalogue(padded, catalogue, root_limit, capacity):
    """Merge-reduce using one overcatalogue covering both range families.

    The caller is responsible for sufficient dyadic capacities and the
    hereditary coverage/bound contract. Small experimental capacities can be
    used, but each actual halving must pass its exact expectation check.
    """
    padded = tuple(padded)
    n = len(padded)
    if (not n or n & (n-1) or type(root_limit) is not int or
        type(capacity) is not int or root_limit < 1 or capacity < root_limit or
        root_limit & (root_limit-1) or capacity & (capacity-1)):
        raise ValueError('input size and positive capacities must be powers of two')
    def halve(slots):
        return paired_halve(slots, _masks(catalogue(slots), len(slots)))[0]
    def visit(start, size):
        if size == 1:
            return (padded[start],)
        half = size//2
        merged = visit(start, half) + visit(start+half, half)
        return halve(merged) if len(merged) == 2*capacity else merged
    result = visit(0, n)
    while len(result) > root_limit:
        result = halve(result)
    return result


def select_supports(cs, rho, catalogue, contact, log2_c, degree, stats=None):
    """Select distinct supports for one parent using one hereditary catalogue.

    catalogue(slots) yields integer masks including *both* families, bounded
    in number by 2**log2_c * (len(slots)+1)**degree, counting duplicates.
    It must include each contact neighbourhood, with position multiplicities.
    contact is Boolean, symmetric, and false on equal labels. The supplied
    supports must be distinct hashable labels. The catalogue and predicate are
    trusted for their semantic completeness and polynomial-size bound.

    Returns a tuple in first-draw order. If stats is a mutable mapping, record
    integer parameters and the actual path and sizes. In particular, the only
    draw-all path is certified by k <= t. Fixed constants give O(k polylog k)
    combinatorial work plus catalogue/contact costs, but the theoretical
    constants can be astronomical; this does not promise practical runtime.
    """
    cs = tuple(cs)
    k = len(cs)
    if len(set(cs)) != k:
        raise ValueError('supports must be distinct hashable labels')
    n = 1 << max(0, (k-1).bit_length()) if k else 1
    eta, cutoff, root, cap, t = logarithmic_parameters(log2_c, degree, rho, n.bit_length()-1)
    if stats is not None:
        stats.update(eta=eta, cutoff=cutoff, root_limit=root, capacity=cap,
                     sample_budget=t, input_size=k, padded_size=n)
    if k <= t:
        if stats is not None:
            stats.update(path='draw-all', compressed_size=k, draws=k, output_size=k)
        return cs
    padded = cs + cs[:n-k]
    sample = compress_overcatalogue(padded, catalogue, root, cap)
    masks = _masks(catalogue(sample), len(sample))
    draws, density = heavy_net(sample, masks, contact, rho, t)
    result = tuple(dict.fromkeys(sample[i] for i in draws))
    if stats is not None:
        stats.update(path='merge-reduce', compressed_size=len(sample), draws=len(draws),
                     output_size=len(result), contact_density=density)
    return result
