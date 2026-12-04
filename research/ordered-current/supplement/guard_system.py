"""Exact direct Dirichlet solve of the adaptive guard race on ordered bits.

No tensor diagonalization, polynomials, independent-at-inspection shortcut,
Monte Carlo or stationarity assumption are used to construct the answer.
Both ends of the interval really can expire, and the observed bit pattern
after a wait is allowed to be arbitrary.  Only at the very end is the
all-occupied result compared to the original proof packet's scalar formula.
"""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys


def solve(A,b):
    """Bareiss, with an independent exact substitution check for every row."""
    d = lcm(*(x.denominator for x in b))
    n = len(b)
    aug = [row[:] + [int(y*d)] for row,y in zip(A,b)]
    prev = 1
    for j in range(n-1):
        pivot = aug[j][j]
        # Strictly diagonally dominant positive M-matrix; no row swaps needed.
        assert pivot > 0
        for i in range(j+1,n):
            c = aug[i][j]
            for k in range(j+1,n+1):
                v = pivot*aug[i][k]-c*aug[j][k]
                q,r = divmod(v,prev)
                assert r == 0
                aug[i][k] = q
            aug[i][j] = 0
        prev = pivot
    x = [F(0)]*n
    for j in reversed(range(n)):
        x[j] = (aug[j][-1] - sum(c*xk for c,xk in zip(aug[j][j+1:n],x[j+1:]))) / F(aug[j][j])
    x = [v/d for v in x]
    assert all(sum(co*xi for co,xi in zip(row,x) if co) == v for row,v in zip(A,b))
    return x


def guard_table(limit):
    W = []
    for m in range(limit+1):
        size = 1<<m
        A = [[0]*size for _ in range(size)]
        rhs = []
        for x in range(size):
            A[x][x] = 4  # scaled physical exit 2, scaling factor 2
            for bit in range(m):
                y = x^(1<<bit)
                rate = 1 if x&(1<<bit) else 2
                A[x][x] += rate
                A[x][y] -= rate
            if x == 0:
                lhs = rhs_end = F(1)  # no replacement: pay the boundary reward
            else:
                # Scan the end which actually expired. Never reuse a scanned bit.
                l = (x&-x).bit_length()
                r = x.bit_length()-1
                lhs = W[m-l][x>>l]
                rhs_end = W[r][x&((1<<r)-1)]
            rhs.append(lhs+rhs_end)
        w = solve(A,rhs)
        assert all(0 < z <= F(1,2) for z in w)
        for x in range(size):
            mirror = sum(((x>>i)&1)<<(m-1-i) for i in range(m))
            assert w[x] == w[mirror]
        W.append(w)
    return W


if __name__ == '__main__':
    assert __debug__
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 -B guard_system.py PATH_TO_EXTRACTED_PROOF_PACKET')
    packet=Path(sys.argv[1]).resolve()
    assert (packet/'shields.py').is_file()
    N = 7
    W = guard_table(N)
    sys.path.insert(0,str(packet))
    from shields import guard_probs
    compressed=guard_probs(N+3)
    for m,v in enumerate(W):
        assert v[-1] == compressed[m+2] <= F(1,2)*F(2,3)**m
        print(f'{m+2} dividers: {len(v)} ordered bit patterns, P = {v[-1]}')
    print('direct two-sided guard Dirichlet PASS:',sum(map(len,W)),'ordered states')
