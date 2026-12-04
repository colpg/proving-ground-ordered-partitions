"""Geometry-specific two-mark bounds from the four-gap and two-gap enclosures."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from shields import box,guard_probs
from fourbox import verify,side
from indexbounds import ceil
from bridge import audit
import sys
def bounds(four,two):
    C,L,U=verify(four,True);T,LT,UT=box(two);assert C<=T
    @cache
    def env(a,d,b,e):
        t=min(T,a),min(T,b);p=(*side(C,a,d),*side(C,b,e))
        lo=max(L[p],LT[t]);hi=min(U[p],UT[t]);assert lo<=hi
        return lo,hi
    @cache
    def interval(a,d,b,e,unknown):
        l,h=env(a,d,b,e);den=comb(a+b,a);return (0 if unknown else l/den,h/den)
    # Cache the allowance for an exterior size f which was not specified.
    @cache
    def neighbor(a,b,d,e):
        if not d:return F(0),F(0)
        low=1;high=-1
        for f in range(C+1):
            l,h=interval(d,f,a,b,T in (a,d));ol,oh=interval(d,f,a+b,e,T in (a,b,d))
            low=min(low,l-oh);high=max(high,h-ol)
        return low,high
    maxv=F(0);g0=F(1);g1=F(0);mn=F(0);pl=F(0);ab=F(0)
    for a in range(1,T+1):
        for b in range(a,T+1):
            for d,e in product(range(T+1),repeat=2):
                l,h=env(a,d,b,e);g0=min(g0,l);g1=max(g1,h)
                vl,vh=interval(a,d,b,e,T in (a,b));maxv=max(maxv,vh)
                l1,h1=neighbor(a,b,d,min(e,C));l2,h2=neighbor(b,a,e,min(d,C))
                mn=min(mn,vl+l1+l2);pl=max(pl,vh+h1+h2)
                ab=max(ab,vh+max(abs(l1),abs(h1))+max(abs(l2),abs(h2)))
    # If there is one or more separator *to the right* of an old tag,
    # its left exterior stays fixed. Its right exterior, beyond that
    # separator, stays fixed for r>=2; at r=1 it can be shortened.
    cap1={};cap2={}
    for a,b in product(range(1,T+1),repeat=2):
        v1=v2=F(0)
        for d in range(C+1):
            for e in range(1,C+1):
                l,h=env(a,d,b,e)
                v2=max(v2,h-l)
                for s in range(1,e+1):
                    sl,sh=env(a,d,b,s)
                    v1=max(v1,h-sl,sh-l)
        cap1[a,b]=v1;cap2[a,b]=v2
    w1=max(cap1.values());R=36;q=F(2,3);p=guard_probs(R)
    J=[F(0)]+[max(min((cap1 if r==1 else cap2)[a,b],w1*p[r])/comb(a+b,a) for a,b in cap1) for r in range(1,R)]
    t=w1*F(1,4)*q**(R-2);tail=t/(1-q);K=[sum(J[s:])+tail for s in range(R)]+[tail]
    B=ab+2*K[1];c=(mn+pl)/2;H=(pl-mn)/2+2*K[1];assert 0<=c<=1
    B2=8*H+sum(2*min(2*H,2*(K[r//2]+K[(r+1)//2])) for r in range(2,2*R))+16*t/(1-q)**2
    def good(n):
        # Use the actual rational-slope endpoints at n; density bounds
        # and contraction improve thereafter in the directions below.
        lo=F(75*n-46,104*n);hi=(F(257935,357572)*(n-1)+2)/n
        a=g0*(1-hi);floor=g0/(g1*(1-lo));gamma=(lo-F(1,n))/(2*(1-lo))-F(5,6)
        f=H/(a*n)
        if f>=1 or gamma<=0:return False
        cf=(1+f)*(1/(1-f)+1/(1-f)**2)
        return (2*H**2+2*B*H+2*maxv*B2+2*cf*H**2)<=gamma*floor*a*a*n
    left=100;right=100000;assert good(right)
    while right-left>1:
        m=(left+right)//2
        if good(m):right=m
        else:left=m
    print('four-gap ordered shielding EXACT',C,'g',float(g0),float(g1),'one-guard width',float(w1),
          'local signed range',float(mn),float(pl),'far one-side',float(K[1]),'B,H,B2,vmax',
          *(ceil(10000*x)/10000 for x in (B,H,B2,maxv)),'uniform n >=',right,flush=True)
    return right,g0,g1,maxv,B,c,H,B2
if __name__=='__main__':
    c=bounds(sys.argv[1],sys.argv[2])
    if len(sys.argv)>3:
        residual=audit(int(sys.argv[3]),sys.argv[2],True,c,'--sharpen' in sys.argv)
        if '--require-all' in sys.argv:assert not residual,residual
