"""Exact check of the shielding proof's four marginal generators, including handoffs.

Inputs are physical cut masks, not the capped lookup tables. All clocks are
integers after multiplying rates by lcm of binomial coefficients.  This is
a finite independent diagnostic, not a proof for arbitrarily large n.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, lcm


def audit(n):
    width = n - 1
    unit = lcm(2, *(comb(s, j) for s in range(2, n+1) for j in range(1, s)))
    sites = tuple(1 << i for i in range(width))
    @cache
    def ordinary(x, p):
        if not x & p:
            return unit
        lower = x & (p-1)
        upper = x & - (2*p)
        i = p.bit_length()
        a = i - lower.bit_length()
        b = ((upper & -upper).bit_length() if upper else n) - i
        d = comb(a+b, a)
        assert unit % d == 0
        return unit // d

    rects = events = guards_tested = moves = 0
    for base in range(1 << width):
        for u,v in combinations((p for p in sites if not base & p), 2):
            barriers = tuple(p for p in sites if u < p < v and base & p)
            if len(barriers) < 2:
                continue
            rects += 1
            initial = (base, base|u, base|v, base|u|v)
            by_corner = [Counter() for _ in range(4)]
            surplus = [0,0]
            def event(rate, dest, clockpos, kind):
                nonlocal events, guards_tested, moves
                assert rate >= 0
                if rate == 0: return
                events += 1
                for h,(old,new) in enumerate(zip(initial,dest)):
                    if old != new:
                        changed = old^new
                        assert changed in sites
                        by_corner[h][changed] += rate
                # Every affected row cross-difference has zero alternating K.
                a,b,c,d = dest
                assert a.bit_count()-b.bit_count()-c.bit_count()+d.bit_count() == 0
                first,second = a^b, a^c
                assert first == c^d and second == b^d
                if not first or not second:
                    assert kind in ('reset up', 'reset down', 'reserved kill')
                    return
                assert first in sites and second in sites and first < second
                common = a&b&c&d
                if first != u or second != v:
                    moves += 1
                    assert kind == 'handoff' and (first == clockpos or second == clockpos)
                for g in barriers:
                    if g == clockpos and kind in ('old death','handoff'):
                        # The tag may land on the ringing guard, not cross it.
                        assert first <= g <= second
                    else:
                        assert common & g and first < g < second
                    guards_tested += 1

            for p in sites:
                if p in (u,v):
                    continue
                if not base & p:
                    event(unit, tuple(x|p for x in initial), p, 'birth')
                    continue
                baseline = ordinary(base,p)
                bi = ordinary(base|u,p)-baseline
                bz = ordinary(base|v,p)-baseline
                assert min(bi,bz) >= 0 and not (bi and bz)
                assert ordinary(base|u|v,p) == baseline+bi+bz <= unit//2
                event(baseline, tuple(x^p for x in initial), p, 'old death')
                for axis,(tag,extra) in enumerate(((u,bi),(v,bz))):
                    surplus[axis] += extra
                    event(extra,tuple((x^p) if x&tag else (x|tag) for x in initial),
                          p,'handoff')
            for a,(tag,other) in enumerate(((u,v),(v,u))):
                assert 0 <= surplus[a] <= unit//2
                death = ordinary(base|tag,tag)
                assert death == ordinary(base|tag|other,tag)
                event(death, tuple(x & ~tag for x in initial),tag,'reset down')
                all_up = tuple(x|tag for x in initial)
                event(unit//2,all_up,tag,'reserved kill')
                event(unit//2-surplus[a],all_up,tag,'reset up')
            for h,x in enumerate(initial):
                assert by_corner[h] == {p:ordinary(x,p) for p in sites}
    return rects,events,guards_tested,moves

if __name__ == '__main__':
    assert __debug__
    totals = [0]*4
    for n in range(2,13):
        vals = audit(n)
        totals = [a+b for a,b in zip(totals,vals)]
        print(n,*vals,flush=True)
    print('physical four-corner marginal/guard PASS: rectangles, transitions, guard checks, handoffs:',*totals)
