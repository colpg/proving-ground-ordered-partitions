"""Exact continuous-barrier calculation. No solver/dependencies/randomness."""
from fractions import Fraction as F
from functools import cache
from indexbounds import local, ceil

@cache
def laplace(s,j):
    # a=(1+3j)/2. Independent of any arrangement or total board size.
    if s==0:return F(1)
    c=F(1+3*j,2+3*j)
    return (1-2*c/3)*laplace(s-1,j)-c*laplace(s-1,j+1)/3

def bounds(last_jump, N=44):
    # For s>=N, A_s <= A_N*(2/3)^(s-N); each s occurs at r=2s,2s+1.
    factor=4 if last_jump else 8
    A=[laplace(s,0) for s in range(N+1)]
    assert all(0<x<=F(2,3)**s for s,x in enumerate(A))
    q=F(2,3)
    finite=[min(F(5,9),factor*A[r//2]) for r in range(2*N)]
    tail=factor*A[-1]
    B=1+sum(finite)+2*tail/(1-q)
    M=sum(r*g for r,g in enumerate(finite))+tail*((4*N+1)/(1-q)+4*q/(1-q)**2)
    B2=8*B+8*M;D=B+1;f=F(1,200)
    assert D+3<=11500*f
    assert (1+f)*(1/(1-f)+1/(1-f)**2)<F(204,100)
    C=(2*D*(D+3)+2*B*D+B2+F(408,100)*D**2)/F(115,1000)**2
    cutoff=max(100000,ceil(C/(F(2,5)*F(155,100))))
    print('continuous barrier', 'last jump' if last_jump else 'no last jump',
          'B <=',ceil(100*B)/100,'B2 <=',ceil(100*B2)/100,'D <=',ceil(100*D)/100,
          'Lip(h) numerator <=',ceil(C),'sufficient n >=',cutoff,flush=True)
    return cutoff
if __name__=='__main__':
    local();bounds(False);bounds(True)
