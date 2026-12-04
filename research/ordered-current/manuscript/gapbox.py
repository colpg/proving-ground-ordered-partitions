"""Uniform signed-tag envelopes for all n via finite capped local states.
Discovery is optional; verify is independent, all inequalities rational."""
from fractions import Fraction as F
from math import comb,ceil,floor
from pathlib import Path
import sys,json
def getdata(C,rational):
    one=F(1) if rational else 1.
    def rr(a,b,unknown):
        H=one/comb(a+b,a);return (0 if unknown else H,H)
    sites=[(a,b) for a in range(1,C+1) for b in range(1,C+1)]
    ix={p:s for s,p in enumerate(sites)};ret=[]
    for a,b in sites:
        v=ix[a,b];r=rr(a,b,C in (a,b));sides=[];born=[]
        for s,t,left in ((a,b,True),(b,a,False)):
            def site(q):return ix[q,t] if left else ix[t,q]
            born.extend(site(h) for h in range(1,s))
            terms=[]
            for d in range(1,C+1):
                lo,hi=rr(d,s,C in (d,s));qlo,qhi=rr(d,s+t,C in (d,s,t))
                # p and delta are nonnegative; their extrema are enclosed
                # even when the truncation makes the attaining d's differ.
                terms.append((site(min(C,s+d)),ix[d,min(C,s+t)],lo,hi,
                              max(0,lo-qhi),hi-qlo))
            sides.append(terms)
        ret.append((v,r,born,sides))
    return ret
def residual(L,H,data):
    lo=[];hi=[]
    for i,(r0,r1),born,sides in data:
        x,y=L[i],H[i]
        A=1-(1+r1)*x+sum(L[k]-x for k in born)
        B=1-(1+r0)*y+sum(H[k]-y for k in born)
        for side in sides:
            # No old neighbor at a physical endpoint contributes zero.
            a0=b0=0
            for k,j,p,q,d,e in side:
                lx=L[k]-x;hy=H[k]-y
                a0=min(a0,(p if lx>=0 else q)*lx-e*H[j])
                b0=max(b0,(q if hy>=0 else p)*hy-d*L[j])
            A+=a0;B+=b0
        lo.append(A);hi.append(B)
    return lo,hi
def verify(fn,quiet=False):
    C,Q,ls,hs=json.loads(Path(fn).read_text())
    assert 2<=C<=70 and Q>0 and len(ls)==len(hs)==C*C
    assert all(type(x) is int for x in ls+hs)
    L=[F(q,Q) for q in ls];H=[F(q,Q) for q in hs]
    assert all(0<x<=y for x,y in zip(L,H))
    assert all(L[a*C+b]==L[b*C+a] and H[a*C+b]==H[b*C+a] for a in range(C) for b in range(C))
    lo,hi=residual(L,H,getdata(C,True));assert min(lo)>=0 and max(hi)<=0,(min(lo),max(hi))
    if not quiet:print('uniform tag box EXACT PASS',C,'g in',min(L),max(H),'min margins',float(min(lo)),float(-max(hi)),flush=True)
    return min(L),max(H)
def generate(C):
    from checkpoint import put
    data=getdata(C,False);L=[4/9 for _ in data];H=[1. for _ in data]
    for it in range(1800):
        a,b=residual(L,H,data);err=max(max(map(abs,a)),max(map(abs,b)))
        if err<1e-8:break
        L=[x+y/(2*C+2) for x,y in zip(L,a)];H=[x+y/(2*C+2) for x,y in zip(H,b)]
    Q=10**8; slack=max(1e-5,4*err)
    ls=[floor((min(x,L[(i%C)*C+i//C])-slack)*Q) for i,x in enumerate(L)]
    hs=[ceil((max(x,H[(i%C)*C+i//C])+slack)*Q) for i,x in enumerate(H)]
    fn=f'gapbox-{C}.json';put(fn,json.dumps([C,Q,ls,hs],separators=(',',':')))
    verify(fn)
if __name__=='__main__':
    if sys.argv[1]=='generate':generate(int(sys.argv[2]))
    else:verify(sys.argv[2])
