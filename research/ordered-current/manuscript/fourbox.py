"""Four-gap enclosure for the single-tag Poisson gradient. All actual distances covered."""
from fractions import Fraction as F
from math import comb,ceil,floor
from pathlib import Path
from itertools import product
import json,sys
def side(C,a,d):return (C,-1) if a>=C else (a,min(d,C))
def keys(C):
    h=[(a,d) for a in range(1,C) for d in range(C+1)]+[(C,-1)]
    return [(*i,*j) for i in h for j in h]
def data(C,exact):
    one=F(1) if exact else 1.;kk=keys(C);ix={p:i for i,p in enumerate(kk)};ret=[]
    def rr(a,b,unknown):
        h=one/comb(a+b,a);return (0 if unknown else h),h
    for i,(a,d,b,e) in enumerate(kk):
        sides=[]
        for rev,(s,t,u,v) in enumerate(((a,d,b,e),(b,e,a,d))):
            def idx(a,d,b,e):
                x=side(C,a,d);y=side(C,b,e)
                return ix[(*y,*x) if rev else (*x,*y)]
            Bs=[]
            for S in ([s] if s<C else range(C,2*C)):
                births=[idx(j,S-j,u,v) for j in range(1,min(S,C))]
                if t>0:births.extend(idx(s,j,u,v) for j in range(1,t))
                Bs.append(births)
            Z=[]
            for D in (range(C+1) if t<0 else [t]):
                if not D:Z.append((i,i,i,0,0,0,0,0,0));continue
                p,q=rr(D,s,C in (D,s));pl,ph=rr(D,s+u,C in (D,s,u))
                for f in range(C+1):
                    if f:fl,fh=rr(f,D,C in (f,D))
                    else:fl=fh=0
                    Z.append((idx(s+D,f,u,v),idx(s,D+f,u,v),idx(D,f,s+u,v),
                              p,q,fl,fh,max(0,p-ph),q-pl))
            sides.append((Bs,Z))
        ret.append((i,rr(a,b,C in (a,b)),sides))
    return ret
def residual(L,H,rows):
    lo=[];hi=[]
    for i,(r,R),ss in rows:
        x=L[i];y=H[i];l=1-(1+R)*x;h=1-(1+r)*y
        for births,opts in ss:
            l+=min(sum(L[j]-x for j in z) for z in births)
            h+=max(sum(H[j]-y for j in z) for z in births)
            m=M=None
            for k,f,j,p,q,fl,fh,de,du in opts:
                dx=L[k]-x;dy=H[k]-y;ex=L[f]-x;ey=H[f]-y
                a=(p if dx>=0 else q)*dx+(fl if ex>=0 else fh)*ex-du*H[j]
                b=(q if dy>=0 else p)*dy+(fh if ey>=0 else fl)*ey-de*L[j]
                m=a if m is None else min(m,a);M=b if M is None else max(M,b)
            l+=m;h+=M
        lo.append(l);hi.append(h)
    return lo,hi
def verify(fn,quiet=False):
    C,Q,l,h=json.loads(Path(fn).read_text());assert 2<=C<=14 and Q>0
    kk=keys(C);assert len(l)==len(h)==len(kk) and all(type(x) is int for x in l+h)
    L=dict(zip(kk,[F(x,Q) for x in l]));H=dict(zip(kk,[F(x,Q) for x in h]))
    for (a,d,b,e),v in L.items():
        x=a,d,b,e;y=b,e,a,d;assert 0<v<=H[x] and L[x]==L[y] and H[x]==H[y]
    lo,hi=residual(list(L.values()),list(H.values()),data(C,True));assert min(lo)>=0 and max(hi)<=0,(min(lo),max(hi))
    if not quiet:print('four-gap EXACT PASS',C,'states',len(kk),'minL/maxH',float(min(L.values())),float(max(H.values())),
                       'max fully fixed width',float(max(H[p]-L[p] for p in L)),flush=True)
    return C,L,H
def generate(C):
    from checkpoint import put
    import numpy as np
    rows=data(C,False);K=len(rows);ii=np.arange(K);low,high=np.array([r for i,r,S in rows]).T
    ss=[]
    for side0 in (0,1):
        opts=[S[side0][1] for i,r,S in rows];sz=max(map(len,opts))
        vv=np.array([o+[o[0]]*(sz-len(o)) for o in opts]);bb=[]
        for i,r,S in rows:
            opts=S[side0][0];bs=[B+[i]*(2*C-len(B)) for B in opts];bb.append(bs+[bs[0]]*(C-len(bs)))
        ss.append((np.array(bb,dtype=np.int32),*(vv[:,:,j].astype(np.int32) for j in range(3)),*(vv[:,:,j] for j in range(3,9))))
    L=np.full(K,4/9);H=np.ones(K)
    for it in range(3000):
        x=1-(1+high)*L;y=1-(1+low)*H
        for D,k,f,j,p,q,fl,fh,d,e in ss:
            x+=(L[D]-L[:,None,None]).sum(axis=2).min(axis=1);y+=(H[D]-H[:,None,None]).sum(axis=2).max(axis=1)
            dx=L[k]-L[:,None];dy=H[k]-H[:,None];ex=L[f]-L[:,None];ey=H[f]-H[:,None]
            x+=(np.where(dx>=0,p,q)*dx+np.where(ex>=0,fl,fh)*ex-e*H[j]).min(axis=1)
            y+=(np.where(dy>=0,q,p)*dy+np.where(ey>=0,fh,fl)*ey-d*L[j]).max(axis=1)
        err=max(abs(x).max(),abs(y).max())
        if err<3e-6:break
        L+=x/(4*C+4);H+=y/(4*C+4)
    kk=keys(C);ix={p:i for i,p in enumerate(kk)};Q=10**8;slack=max(3e-5,4*err)
    ls=[];hs=[]
    for i,(a,d,b,e) in enumerate(kk):
        j=ix[b,e,a,d];ls.append(floor((min(L[i],L[j])-slack)*Q));hs.append(ceil((max(H[i],H[j])+slack)*Q))
    fn=f'fourbox-{C}.json';put(fn,json.dumps([C,Q,ls,hs],separators=(',',':')));verify(fn)
if __name__=='__main__':
    if sys.argv[1]=='generate':generate(int(sys.argv[2]))
    else:verify(sys.argv[2])
