"""Exact finite coefficient tests for Rossi-type shape currents.
Optional generation needs highspy; verification uses only Fraction arithmetic."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from pathlib import Path
import sys,json
def problem(S,direction):
    up=direction=='up'; keys=[(a,b) for a in range(1,S) for b in range(a,S-a+1)]; dim=len(keys)+1
    # An affine form has the constant at the end.
    def unit(i,v=1):
        w=[F(0)]*(dim+1);w[i]=F(v);return tuple(w)
    def add(*vs):return tuple(map(sum,zip(*vs)))
    def mul(a,v):return tuple(a*x for x in v)
    def con(x):return unit(-1,x)
    zero=con(0); var={k:unit(i) for i,k in enumerate(keys)};c=unit(dim-1)
    def u(a,b):
        if not a or not b:return zero
        return var.get(tuple(sorted((a,b))),con(1 if up else 0))
    def e(a,b):return mul(F(1,comb(a+b,a)),u(a,b)) if a*b else zero
    R={n:add(zero,*(u(a,n-a) for a in range(1,n))) for n in range(1,2*S+3)}
    rows=[]
    for a,b in combinations_with_replacement(range(1,S+2),2):
        # RHS - edge for up; edge - RHS for down. For omitted tail
        # values the exact RHS is monotone or constant as appropriate.
        pair=add(mul(F(1,2),add(R[a],R[b])),c,con(-F(a+b,2)),mul(-1,e(a,b)))
        rows.append(pair if up else mul(-1,pair))
    if up:
        for s in range(1,S+1):rows.append(add(con(s-1),mul(-1,R[s])))
        for a,b in keys:rows.append(add(R[a+b],mul(-1,R[a]),mul(-1,R[b])))
    else:
        # When a+b>S, the old incident edges have zero weights and all
        # new contributions are nonnegative. Otherwise all possible
        # exterior types, and their absence, are covered here.
        for a,b in keys:
            for x in range(S+1):
                for y in range(S+1):
                    rows.append(add(e(a,b),e(x,a),mul(-1,e(x,a+b)),e(b,y),mul(-1,e(a+b,y))))
    for i in range(len(keys)):rows.append(unit(i))
    return keys,dim,sorted(set(rows)),R
def exactify(sol,rows):
    dim=len(sol)
    def dot(r,v):return r[-1]+sum(x*y for x,y in zip(r,v))
    for den in (10**4,10**6,10**9):
        v=[F(x).limit_denominator(den) for x in sol]
        if all(dot(r,v)>=0 for r in rows):return v
    # Active rational equations are suggestions only. All original
    # inequalities are checked independently after solving these.
    base={}
    for eq in sorted(rows,key=lambda r:abs(dot(r,sol))/(max(map(abs,r)) or 1)):
        v=list(eq)
        for i,z in sorted(base.items()):
            if v[i]:
                t=v[i];v=[a-t*b for a,b in zip(v,z)]
        i=next((j for j in range(dim) if v[j]),None)
        if i is not None:
            t=v[i];base[i]=[x/t for x in v]
            if len(base)==dim:break
    assert len(base)==dim
    v=[F(0)]*dim
    for i,z in sorted(base.items(),reverse=True):v[i]=-dot(z,v)
    assert all(dot(r,v)>=0 for r in rows)
    return v
def work(S,direction,generate):
    fn=Path(f'slope-{direction}-{S}.json');keys,d,rows,R=problem(S,direction);up=direction=='up'
    if generate:
        import highspy as hs,numpy as np
        h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('primal_feasibility_tolerance',1e-9)
        inf=hs.kHighsInf;h.addVars(d,np.zeros(d),np.full(d,1000.0));h.changeColCost(d-1,1 if up else -1)
        for r in rows:
            ix=[i for i in range(d) if r[i]]
            if ix:h.addRow(-float(r[-1]),inf,len(ix),np.array(ix,dtype=np.int32),np.array([float(r[i]) for i in ix]))
            else:assert r[-1]>=0
        h.run();assert h.getModelStatus()==hs.HighsModelStatus.kOptimal
        v=exactify(h.getSolution().col_value,rows);fn.write_text(json.dumps(list(map(str,v))))
    v=list(map(F,json.loads(fn.read_text())));assert len(v)==d and all(r[-1]+sum(a*b for a,b in zip(r,v))>=0 for r in rows)
    RR={s:z[-1]+sum(a*b for a,b in zip(z,v)) for s,z in R.items()}
    c=v[-1]; H=(max if up else min)((s-RR[s])/2 for s in range(1,S+2))
    assert c>0 and RR[2]>0
    if up:
        assert all(RR[s]>0 for s in range(2,S+2))
        # For a+b>S the old sum is a+b-1 and both new sums are
        # at most a-1,b-1, so the loss on splitting is >=1.
        delta=min([F(1)]+[RR[a+b]-RR[a]-RR[b] for a,b in keys])
        if S==8:assert (c,H,delta)==(F(104,75),F(52,75),F(58,75))
        print('guaranteed loss of upward score on splitting',delta)
    if not up and S==10:assert (c,H)==(F(357572,257935),F(1,2))
    print(direction,S,'slope',1/c,float(1/c),'c',c,'endpoint H',H,'threshold k/n (up: c*k+2H<=n, down: c*(k-1)+2H>=n)',flush=True)
    return c,H
if __name__=='__main__':
    for z in sys.argv[2:]:
        direction,s=z.split(':');work(int(s),direction,sys.argv[1]=='generate')
