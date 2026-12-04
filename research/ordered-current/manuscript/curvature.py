"""A geometry-aware exact finite contraction bound; no graph search."""
from fractions import Fraction as F
from math import comb
from functools import cache
@cache
def R(a,b):return F(1,comb(a+b,a))
@cache
def penalty(e):
    # The common mask C has k blocks with total excess e=n-k.
    # Each actual block size, including either exterior one, is <=e+1.
    @cache
    def row(a,b):return max([F(0)]+[R(d,a)-R(d,a+b) for d in range(1,e+2)])
    best=F(-1);arg=0
    for s in range(2,e+2):
        b=max(row(a,s-a)+row(s-a,a) for a in range(1,s))
        p=b-F(max(0,s-4),3*e)
        if p>best:best=p;arg=s
    return best,arg
def sharp(n,k):
    e=n-k;p,_=penalty(e)
    return F(k-1,2*e)-F(1,3)-p
if __name__=='__main__':
    print('critical edge',penalty(47),sharp(168,121),float(sharp(168,121)))
