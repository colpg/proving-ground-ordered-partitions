"""Exact verifier, independent of LP / target-split coefficients. Python stdlib only."""
from collections import Counter,defaultdict
from math import prod,factorial,comb
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
from pathlib import Path
from fractions import Fraction
import sys,json,random

@lru_cache(None)
def partitions(e,mx):
 if e==0:return ((),)
 return tuple((x,)+tail for x in range(1,min(mx,e)+1) for tail in partitions(e-x,x))
def profiles(n,k):
 return [tuple(sorted((1,)*(k-len(p))+tuple(i+1 for i in p))) for p in partitions(n-k,n-k) if len(p)<=k]
def orbit(h):
 return factorial(sum(h))*factorial(len(h))//(prod(map(factorial,h))*prod(map(factorial,Counter(h).values())))
def verify(path,spot=False):
 data=json.loads(Path(path).read_text())
 if isinstance(data,list):
  n,j,up_flag,groups=data
  def expanded():
   for tail,rows in groups:
    assert all(isinstance(t,int) and t>1 for t in tail) and tail==sorted(tail) and len(tail)<=j+1
    h=(1,)*(j+1-len(tail))+tuple(tail)
    for tag,a,b,w in rows:yield h,tag,a,b,w
  data={'n':n,'j':j,'up':up_flag,'v':expanded()}
 n,j=data['n'],data['j'];k=j+1
 hi={h:orbit(h) for h in profiles(n,k)};lo={h:orbit(h) for h in profiles(n,j)}
 up=sum(hi.values())>sum(lo.values());assert up==data.get('up',False)
 sg=1 if not up else -1;tab=defaultdict(dict)
 for h,kind,a,b,value in data['v']:
  h=tuple(h);assert h in hi and kind in ('D','U','V') and a in h and type(value) is int
  assert (kind,a,b) not in tab[h];tab[h][kind,a,b]=value
 assert set(tab)==set(hi)
 worst_src=10**80;worst_dst=-10**80;least=10**80;nums=Counter()
 for h,amount in hi.items():
  t=tab[h];m=Counter(h);mks=list(m)
  def V(a,b):return t.get(('V',a,b),0)
  def U(a):return t.get(('U',a,0),0)
  def D(a,b):return t.get(('D',min(a,b),max(a,b)),0)
  pairs=[(a,b) for a in mks for b in mks if m[b]>(a==b)]
  total=sum(m[a]*(m[b]-(a==b))*V(a,b) for a,b in pairs)
  # Every vertex of the path except the two endpoints contributes twice.
  discrepancy=min(sg*(D(a,b)-U(a)-U(b)) for a,b in pairs)
  w=sg*(total+2*sum(count*U(x) for x,count in m.items()))+j*discrepancy
  worst_src=min(worst_src,w-max(sg*(U(a)+U(b)) for a,b in pairs))
  for a,d in pairs:
   # If all other blocks sit to the right their contribution is V(a,x).
   # Moving any one left changes the total by V(d,x)-V(a,x).
   floor=D(a,d)+V(a,d)+V(d,a)
   for x,c in m.items():
    c-=int(x==a)+int(x==d);floor+=c*(V(a,x)+min(0,V(d,x)-V(a,x)))
   least=min(least,floor)
   c=list(h);c.remove(a);c.remove(d);c.append(a+d);dest=tuple(sorted(c))
   # Random arrangement of k distinct labelled blocks: a specified directed
   # adjacency has chance 1/k; a specified primary points to its anchor
   # with chance 2/k, and to each other candidate with chance 1/k.
   flow=m[a]*(m[d]-int(d==a))*D(a,d)
   for b in m:
    if m[b]>(a==b):
     flow+=m[a]*(m[b]-int(b==a))*(m[d]-int(d==a)+int(b==d))*V(a,b)
   nums[dest]+=amount*flow
 target={}
 for c,amount in lo.items():
  load,rem=divmod(nums[c],amount*k);assert rem==0
  target[c]=load;worst_dst=max(worst_dst,sg*load)
 assert least>=0 and worst_src>=worst_dst and min(sg*worst_dst,sg*worst_src)>0,(least,worst_src,worst_dst)
 if spot:
  rng=random.Random(1249);keys=list(lo)
  for h in [keys[0],keys[-1],*rng.sample(keys,min(24,len(keys)))]:
   for _ in range(2):
    row=list(h);rng.shuffle(row);out=0
    for i,s in enumerate(row):
     for a in range(1,s):
      b=s-a;t=tab[tuple(sorted(row[:i]+[a,b]+row[i+1:]))]
      v=lambda x,y:t.get(('V',x,y),0)
      edge=t.get(('D',min(a,b),max(a,b)),0)+v(a,b)+v(b,a)
      edge+=sum(v(b,x) for x in row[:i])+sum(v(a,x) for x in row[i+1:])
      assert edge>=0;out+=comb(s,a)*edge
    assert out==target[h],(h,out,target[h])
 print(n,j,'up' if up else 'down','exact PASS; edge,fine bound,coarse bound:',least,sg*worst_src,sg*worst_dst,flush=True)
 return n,j
if __name__=='__main__':
 for f in sys.argv[1:]:verify(f,True)
