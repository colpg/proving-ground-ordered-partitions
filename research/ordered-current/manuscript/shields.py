"""Exact two-guard envelope and locally weighted derivative budget."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json,sys
from indexbounds import ceil
from gapbox import verify
def box(fn):
    verify(fn,True)
    C,Q,ls,hs=json.loads(Path(fn).read_text());L={};H={}
    for a in range(1,C+1):
        for b in range(1,C+1):
            i=(a-1)*C+b-1;L[a,b]=F(ls[i],Q);H[a,b]=F(hs[i],Q)
    return C,L,H
def local_rates(C,L,H):
    g0=min(L.values());g1=max(H.values());w1=max(H[p]-L[p] for p in L)
    def interval(a,b,unk):
        val=F(1,comb(a+b,a));p=(min(C,a),min(C,b))
        return (0 if unk else val)*L[p], val*H[p]
    maxraw=max(H[a,b]/comb(a+b,a) for a,b in L)
    pl=mn=ab=0
    for a,b in L:
        zl,zu=interval(a,b,C in (a,b));low=zl;high=zu;absum=zu
        for s in (a,b):
            dl=[0];dh=[0]
            for d in range(1,C+1):
                ol,oh=interval(d,a+b,C in (d,a,b));nl,nh=interval(d,s,C in (d,s))
                dl.append(nl-oh);dh.append(nh-ol)
            low+=min(dl);high+=max(dh);absum+=max(-min(dl),max(dh))
        pl=max(pl,high);mn=min(mn,low);ab=max(ab,absum)
    return g0,g1,w1,maxraw,mn,pl,ab
def guard_probs(R):
    # r=0 unused, r=1 already at one guard; two initially occupied guards
    # must survive only until first expiry, W~Exp(1), with killing rate 1.
    p=[F(1),F(1)];u=[F(1)]
    for r in range(2,R):
        w=[2*x/F(4+3*j) for j,x in enumerate(u)]
        p.append(sum(w));v=[F(0)]*(len(u)+1)
        for j,x in enumerate(u):
            d=w[j]-x;v[j]+=x+2*d/3;v[j+1]+=d/3
        u=v
        assert 0<p[-1]<=F(1,2)*F(2,3)**(r-2)
    return p
def calc(fn,verbose=True,details=False):
    C,L,U=box(fn)
    g0,g1,w1,maxv,mn,pl,ab=local_rates(C,L,U)
    R=48;q=F(2,3);p=guard_probs(R)
    S=[F(0)]+[max(min(U[a,b]-L[a,b],w1*p[r])/comb(a+b,a) for a,b in L) for r in range(1,R)]
    t=w1*F(1,4)*q**(R-2);tail=t/(1-q)
    K=[sum(S[j:])+tail for j in range(R)];K.append(tail)
    B=ab+2*K[1];c=(mn+pl)/2;H=(pl-mn)/2+2*K[1]
    assert 0<=c<=1
    # Two occupied sites per r at most. At r=0 and 1 use signed-range length.
    B2=8*H+sum(2*min(2*H,2*(K[r//2]+K[(r+1)//2])) for r in range(2,2*R))
    B2+=16*t/(1-q)**2
    lo=F(720,1000);hi=F(724,1000);n0=500
    assert (75*n0-46)/F(104)>=lo*n0 and F(75,104)>lo
    assert F(257935,357572)*(n0-1)+2<=hi*n0 and F(257935,357572)<hi
    a=g0*(1-hi);base=g0/(g1*(1-lo));gamma=(lo-F(1,n0))/(2*(1-lo))-F(5,6)
    def works(n):
        f=H/(a*n)
        if f>=1:return False
        coef=(1+f)*(1/(1-f)+1/(1-f)**2)
        Z=2*H**2+2*B*H+2*maxv*B2+2*coef*H**2
        return Z<=gamma*base*a*a*n
    l=n0-1;h=200000;assert works(h)
    while h-l>1:
        m=(l+h)//2
        if works(m):h=m
        else:l=m
    if verbose:
        show=lambda x:ceil(100000*x)/100000
        print('ordered shielding EXACT',C,'step B',show(B),'center c',float(c),'radius H',show(H),
              'mixed B2',show(B2),'v max',show(maxv),'sufficient n >=',h,flush=True)
    return (h,g0,g1,maxv,B,c,H,B2) if details else h
if __name__=='__main__':calc(sys.argv[1])
