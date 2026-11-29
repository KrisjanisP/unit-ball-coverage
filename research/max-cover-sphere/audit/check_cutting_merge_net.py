"""Run: python3 audit/check_cutting_merge_net.py (also with python3 -O)."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cutting_merge_net import (conditional_failure, paired_halve, compress, heavy_net, parameters, select,
                               logarithmic_parameters, compress_overcatalogue, select_supports)


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def main():
    # Enumerate every mixed and degenerate mask and every conditional prefix.
    for n in (2, 4, 6, 8):
        for mask in range(1 << n):
            for length in range(n//2+1):
                for prefix in product((0, 1), repeat=length):
                    failures = 0
                    for tail in product((0, 1), repeat=n//2-length):
                        choices = prefix+tail
                        hits = sum((mask >> (2*i+x)) & 1 for i, x in enumerate(choices))
                        diff = 2*hits-mask.bit_count()
                        failures += abs(diff)**4 > n**3
                    check(conditional_failure(n, mask, prefix) == F(failures, 2**(n//2-length)), 'conditional enumeration')
    # Nonzero conditional failures and averaging beyond the degenerate small sizes.
    m = sum(1 << (2*i) for i in range(16))
    check(conditional_failure(32, m, ()) == F(34, 65536), 'nonzero binomial tail')
    for prefix in ((), (0,), (1, 0, 1), (0,)*15):
        check(conditional_failure(32, m, prefix) ==
              (conditional_failure(32, m, prefix+(0,)) + conditional_failure(32, m, prefix+(1,)))/2,
              'conditional averaging')
    slots = tuple(range(8))
    masks = (0b01010101, 0b00110011, 0, 255)
    retained, choices = paired_halve(slots, masks)
    check(len(retained) == 4 and all(retained[i] == 2*i+choices[i] for i in range(4)), 'paired slots')
    for m in masks:
        check(abs(2*sum((m >> i)&1 for i in retained)-m.bit_count())**4 <= 8**3, 'halving guarantee')
    # Force actual tree and root halving at tiny supplied capacities.
    def cat(s):
        return ([sum((1 << i) for i, x in enumerate(s) if x % 2)], [0])
    out = compress(tuple(range(32)), cat, 2, 0, 4, 8)
    check(len(out) == 4 and set(out) <= set(range(32)), 'tree compression')
    s = ('a', 'a', 'b', 'c')
    draws, density = heavy_net(s, (0b0111, 0b1011), lambda a,b: a != b, 2, 3)
    check(all(any(m & (1 << i) for i in draws) for m in (0b0111, 0b1011)), 'heavy hits')
    z = sum(s[draws[i]] != s[draws[j]] for i in range(3) for j in range(i+1, 3))
    check(F(z) < 4*9*density, 'contact penalty')
    eta, cutoff, root, cap, t = parameters(1, 0, 2, 5)
    check(eta == F(1,32) and cutoff <= root <= cap and t > 0, 'parameters')
    check(select(tuple(range(t)), lambda s: (_ for _ in ()).throw(AssertionError()), lambda a,b: False, C=1,d=0,rho=2) == tuple(range(t)), 'draw all')
    calls = []
    def empty(s):
        calls.append(s)
        return (), ()
    result = select(tuple(range(t+1)), empty, lambda a,b: False, C=1,d=0,rho=2)
    check(calls and result == (0,), 'general path and collapse')
    huge = 3**512 + 2*165*512 + 2
    lp = logarithmic_parameters(huge, 165*512, 2, 10)
    check(lp[1].bit_length() < 2000 and lp[4] > huge, 'huge logarithmic constants')
    stats = {}
    check(select_supports((1, 2), 2, lambda s: 1/0, lambda x,y: False,
                          huge, 165*512, stats) == (1, 2), 'huge draw all')
    check(stats['path'] == 'draw-all' and stats['sample_budget'] >= 2, 'huge stats')
    stats = {}
    budget = logarithmic_parameters(0, 0, 2, 5)[4]
    calls.clear()
    def single(s):
        calls.append(s)
        return ()
    result = select_supports(tuple(range(budget+1)), 2, single,
                             lambda x,y: False, 0, 0, stats)
    check(calls and result == (0,) and stats['path'] == 'merge-reduce', 'single catalogue path')
    mixed = sum(1 << (2*i) for i in range(16))
    chosen, choices = paired_halve(tuple(range(32)), (mixed,))
    check(conditional_failure(32, mixed, ()) > 0 and
          conditional_failure(32, mixed, choices) == 0 and len(chosen) == 16,
          'nontrivial conditioning')
    out = compress_overcatalogue(tuple(range(32)), lambda s: (0,), 4, 8)
    check(len(out) == 4, 'single catalogue tree and root')
    print('PASS exhaustive conditional expectations, paired halving, merge-reduce, heavy net, fast and general paths')


if __name__ == '__main__':
    main()
