"""Rational certificate for the spatial constants of the unit-birth proof.
No probability draws / floating point are needed for any upper bound."""
from fractions import Fraction as F
from math import comb,isqrt
def ceil(q):return -((-q.numerator)//q.denominator)
def exp_minus(x):
    # Alternating enclosure since the terms are decreasing after degree
    # 2 (here x<=2); use one even and the following odd partial sum.
    t=F(1);z=t
    for i in range(1,25):t*=-x/i;z+=t
    return z+t*(-x)/25,z
def local():
    R=lambda a,b:F(1,comb(a+b,a))
    def row(a,b):
        # for d>=41, 1/binom(d+a,a)<=1/42 for a>=1.
        return max([F(1,42)]+[R(d,a)-R(d,a+b) for d in range(1,41)])
    tests={(a,b) for a in (1,2) for b in range(a,9)}
    assert all(row(a,b)+row(b,a)<=F(1,2) for a,b in tests)
    # For binom(a+b,a)>=8 the other bound follows from b<=1/2.
    for a,b in tests:
        v=row(a,b)+row(b,a); r=R(a,b)
        assert 9*v+4*r<=5
    print('local finite cases PASS; 4/9 gradient, 1/2 branching',flush=True)
def slab(T,s,Q,single=False):
    # Integrate on intervals j*T < t <= (j+1)*T. The mean
    # disagreement decays e^-t/2; its second moment <=3 e^-t/2.
    l1,h1=exp_minus(T/2);l2,h2=exp_minus(T/4)
    p=F((F(2,3)*l1*10000).__floor__(),10000)
    dt=0;P=0;N=ceil(F(72)/T);den=p.denominator**s
    A=ceil(Q*2*(1-l1));B=ceil(Q*F(17321,10000)*4*(1-l2))
    tf=0
    for j in range(N):
        if j<=s:P+=comb(s,j)*p.numerator**j*(p.denominator-p.numerator)**(s-j)
        upper=1+isqrt(P*Q*Q//den)
        dt+=((A*P+den-1)//den) if single else min(A,(B*upper+Q-1)//Q)
        A=ceil(A*h1);B=ceil(B*h2)
    return dt+ceil(2*Q*h1**N)
def constants(single=False):
    local();Q=10**15;N=640
    tau=[F(1),F(3,2),F(2)]
    I=[min([slab(t,s,Q,single) for t in tau]+([ceil(F(2*Q,s+1))] if single else [])) for s in range(N//2+1)]
    G=[min(F(5,9),F(4*I[r//2],Q)) for r in range(N+1)]
    # In the unit slabs p>=.4, E exp(G_geom/10)<1.32.
    # log(1.32)<.28, sqrt(6*1.32)<2.82, integrated moment<26.
    # Splitting floor(r/2) and the harmless discretization factor give 108.
    q=F(40,41);rem=N+1
    tail=108*q**rem/(1-q); moment=tail*(rem+q/(1-q))
    B=ceil(1+sum(G)+tail);B2=ceil(8*B+8*(sum(i*x for i,x in enumerate(G))+moment))
    # gamma>=.4, min P>=1.55/n, |S|>=.115 n, sum min(v,v')<=.37n.
    # Leading term, variation of v and d, and the varies-with-S denominator.
    A=F(115,1000); D=B+1
    if single:
        assert D<=50 and F(D,11500)<=F(1,200) and F(D+3,11500)<=F(1,200)
        f=F(1,200);assert (1+f)*(1/(1-f)+1/(1-f)**2)<F(204,100)
        constant=(2*D*(D+3)+2*B*D+B2+F(408,100)*D*D)/A**2
    else:constant=(2*D*(D+3)+2*B*D+B2)/A**2 + 4*D**2*F(37,100)/A**3
    cutoff=ceil(constant/(F(2,5)*F(155,100)))
    print('integer bounds: V-vector',B,'mixed variation',B2,'U jump',D,'Lip(h) constant ceiling',ceil(constant),'cutoff',cutoff,flush=True)
    return B,B2,cutoff
if __name__=='__main__':
    import sys
    constants('--single' in sys.argv)
