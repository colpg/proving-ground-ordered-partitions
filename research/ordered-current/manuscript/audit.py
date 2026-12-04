"""Independent rational verifier for the two-mark data. Needs only Python stdlib.
No imports, constraint coefficients, or probability rounding from the solver.
One can feed in any nonnegative rational table satisfying the tests below.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial as fac,prod
from pathlib import Path
import json,sys

@lru_cache(None)
def shapes(n,k,small=1):
    if k==0:return ((),) if n==0 else ()
    return tuple((x,)+tail for x in range(small,n//k+1)
                 for tail in shapes(n-x,k-1,x))
def mass(h):
    return fac(sum(h))*fac(len(h))//(prod(fac(s) for s in h)*prod(fac(a) for a in Counter(h).values()))

def verify(path):
    data=json.loads(path.read_text());n=data['n'];j=data['j'];k=j+1
    small={h:mass(h) for h in shapes(n,j)};large={h:mass(h) for h in shapes(n,k)}
    forward=sum(small.values())<=sum(large.values());assert forward==data['up']
    ss=defaultdict(F);arrivals=defaultdict(F);seen=set();signed=data.get('signed',False);per=defaultdict(F)
    for vals,a,b,num,den in data['masses']:
        h=tuple(vals);m=Counter(h);p=F(num,den)
        assert h in large and (signed or p>0) and m[a]>=1 and m[b]>(a==b) and (h,a,b) not in seen
        if signed:per[h,a,b]=p/(m[a]*(m[b]-(a==b)))
        seen.add((h,a,b));ss[h]+=p
        for d,md in m.items():
            if md<=(a==d):continue
            freq=F(md-(d==a)+(d==b),k)
            dest=list(h);dest.remove(a);dest.remove(d);dest.append(a+d)
            arrivals[tuple(sorted(dest))]+=large[h]*p*freq
    assert set(ss)==set(large) and all(t==1 for t in ss.values())
    if signed:
        for h in large:
            m=Counter(h)
            for a in m:
                for b in m:
                    if a>b or m[b]<=(a==b):continue
                    low=per[h,a,b]+per[h,b,a]+sum((md-(d==a)-(d==b))*min(per[h,a,d],per[h,b,d]) for d,md in m.items())
                    assert low>=0,('negative actual edge',a,b,float(low))
    assert set(arrivals)<=set(small) and sum(arrivals.values())==sum(large.values())
    loads=[arrivals[c]/v for c,v in small.items()]
    b=min(loads) if forward else max(loads)
    assert (b>=1 if forward else b<=1),(n,j,b)
    return n,j,forward,b
if __name__=='__main__':
    limit=int(sys.argv[1]);directory=Path(__file__).parent
    good={}
    for file in directory.glob('anchor-*-*.json'):
        n,j,up,v=verify(file);good[n,j]=v
    misses=[];needed=0;ranks=[1]
    for n in range(1,limit+1):
        last=ranks+[0];ranks=[0]+[k*(last[k]+last[k-1]) for k in range(1,n+1)]
        peak=ranks.index(max(ranks))
        for j in range(1,n):
            assert (ranks[j]<=ranks[j+1] if j<peak else ranks[j]>=ranks[j+1])
            outside=(3*j<=2*n or 39*j<=28*n-36) if j<peak else (11*j>=8*n-2 or 18*j>=13*n+5)
            if outside:continue
            needed+=1
            if (n,j) not in good:misses.append((n,j))
    prefix=misses[0][0]-1 if misses else limit
    print(f'n=1..{limit}: outside the published ranges, {needed-len(misses)}/{needed} exact pairs pass, contiguous prefix through {prefix}.')
    print('Missing pairs:',misses)
    for (n,j) in [(32,23),(35,25),(46,33),(57,41),(71,51)]:
        if (n,j) in good:print(n,j,'extremum',float(good[n,j]))
