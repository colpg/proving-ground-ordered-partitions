"""Use the actual rank sizes, grand mean, and ordinary (not normalized) Hall.
Exact test of every otherwise-uncovered pair in the finite gap. No LP."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from shields import calc
import sys
def audit(first,fn,verbose=True,constants=None,sharpen=False):
    cutoff,g0,g1,maxv,B,c,H,B2=constants or calc(fn,False,True);r=[1];uncovered=[];hist=Counter()
    for n in range(1,cutoff):
        old=r+[0];r=[0]+[k*(old[k-1]+old[k]) for k in range(1,n+1)]
        if n<first:continue
        m=F(sum(k*z for k,z in enumerate(r)),sum(r))
        for k in range(1,n):
            up=r[k]<r[k+1]
            if (3*k<=2*n or 39*k<=28*n-36 or 104*k+46<=75*n) if up else (11*k>=8*n-2 or 18*k>=13*n+5 or 357572*(k-1)>=257935*(n-1)):
                hist['outer']+=1;continue
            eta=k-m+c; e=n-k; Vdef=max(0,(eta if up else -eta)+H)
            if Vdef==0:hist['oriented current']+=1;continue
            s0=g0*(e-1);assert s0>H
            delta=F(abs(r[k]-r[k+1]),r[k+1]);theta=Vdef/(Vdef+s0*delta)
            f=H/s0;cc=(1+f)*(1/(1-f)+1/(1-f)**2)
            lip=(2*H*abs(eta)+2*B*H+2*maxv*B2+2*cc*H**2)/s0**2
            gamma=F(k-1,2*e)-F(5,6);floor=g0/(g1*e)
            if gamma>0 and theta*lip<=gamma*floor:hist['ordinary correction']+=1;continue
            if sharpen:
                from curvature import sharp
                better=sharp(n,k)
                if better>0 and theta*lip<=better*floor:
                    hist['geometry-aware correction']+=1
                    if verbose: print('geometry PASS',n,k,'required contraction',float(theta*lip/floor),'certified',float(better),flush=True)
                    continue
            uncovered.append((n,k,up));hist['needs independent certificate']+=1
    assert sum(hist.values())==(cutoff-1)*(cutoff-2)//2-(first-1)*(first-2)//2
    if verbose:
        print('every order',first,'through',cutoff-1,'counts',dict(hist),'uncovered pairs',len(uncovered),flush=True)
        print(' '.join(f'{n}:{k}:{"up" if u else "down"}' for n,k,u in uncovered),flush=True)
    return uncovered
if __name__=='__main__':audit(int(sys.argv[1]),sys.argv[2])
