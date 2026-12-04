"""Independent physical-board implementation of both flagged residual signs.
Exhaustive on small boards plus fixed, reproducible sparse/dense large controls.
This is a cross-check of the abstract verifier, not a substitute for it."""
from bisect import bisect_left
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json,random
from functools import cache
@cache
def R(a,b):return F(1,comb(a+b,a))
def run():
    C,Q,ls,hs=json.loads((Path(__file__).parent/'fourbox-8.json').read_text())
    codes=[(a,d) for a in range(1,C) for d in range(C+1)]+[(C,-1)]
    ix={c:i for i,c in enumerate(codes)};num=len(codes)
    def typ(a,d):return (C,-1) if a>=C else (a,min(d,C))
    def gap(n,x,i):
        div=[0,*sorted(x-{i}),n];t=bisect_left(div,i);l,r=div[t-1:t+1]
        return i-l,(l-div[t-2] if t>=2 else 0),r-i,(div[t+1]-r if t+1<len(div) else 0)
    def test(n,x,i):
        def idx(y,j):
            a,d,b,e=gap(n,y,j);return num*ix[typ(a,d)]+ix[typ(b,e)]
        def raw(y,j):
            a,d,b,e=gap(n,y,j);return R(a,b)
        assert i not in x
        yi=x|{i};idx0=idx(x,i);L,H=ls[idx0],hs[idx0];r=raw(x,i)
        low=Q-(1+r)*L;high=Q-(1+r)*H
        for j in range(1,n):
            if j==i:continue
            if j in x:
                k=idx(x-{j},i);jt=idx(x-{j},j);ra=raw(yi,j);diff=ra-raw(x,j)
                assert diff>=0
                low+=ra*(ls[k]-L)-diff*hs[jt];high+=ra*(hs[k]-H)-diff*ls[jt]
            else:
                k=idx(x|{j},i);low+=ls[k]-L;high+=hs[k]-H
        assert low>=0 and high<=0,(n,x,i,low,high)
    ct=0
    for n in range(2,11):
        for mask in range(1<<(n-1)):
            x={j for j in range(1,n) if mask>>(j-1)&1}
            for i in set(range(1,n))-x:test(n,x,i);ct+=1
    rng=random.Random(292777)
    for n in (17,31,56,95,168,199,513):
        for frac in (0,F(1,10),F(1,2),F(4,5),F(97,100)):
            x={j for j in range(1,n) if rng.random()<frac};missing=sorted(set(range(1,n))-x)
            for i in rng.sample(missing,min(3,len(missing))):test(n,x,i);ct+=1
    print('independent full-generator residual PASS',ct,'boards with marked site; small exhaustive, larger diagnostic',flush=True)
if __name__=='__main__':run()
