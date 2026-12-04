"""All bounds rounded outward. Two tagged changes + centered rank correction."""
from fractions import Fraction as F
from barrier_exact import laplace
from indexbounds import ceil,local

def constants():
    local(); q=F(2,3);N=72
    # Entries 2N,2N+1,... are bounded in pairs by T*q^j.
    T=4*laplace(N,0)
    G=[]
    for r in range(2*N):
        rect=min(F(1),F(6,(r+1)*(r+2))) if r else F(1)
        G.append(min(F(5,9)*rect,4*laplace(r//2,0)))
    R=2*N
    tail=2*T/(1-q);momenttail=T*((2*R+1)/(1-q)+4*q/(1-q)**2)
    total=sum(G)+tail;B=total+F(5,6);H=total+F(5,12);c=F(5,12)
    # Per occupied site (at most two per r). Keep the uniform cap also
    # when splitting into two one-sided tails. At s>=R use geometric sums.
    tails=[sum(G[s:])+tail for s in range(R)]
    B2=8*H+8*sum(min(H,x) for x in tails[1:])+8*(momenttail-(R-1)*tail)
    # Sum_{s>=R} sum_{l>=s}G(l) = sum_{l>=R}(l-R+1)G(l).
    # For n>=1000, use the rational-slope uncovered window to assert densities;
    # n0 printed below is verified >=1000. The inequalities here are for the
    # lower endpoint, whose margins then increase linearly with n.
    n0=1000; lo=F(720,1000);hi=F(724,1000)
    assert (75*n0-46)/F(104)>=lo*n0 and F(75,104)>lo
    assert (F(257935,357572)*(n0-1)+2)<=hi*n0 and F(257935,357572)<hi
    a=F(4,9)*(1-hi);base=F(4,9)/(1-lo)
    gamma=(lo-F(1,n0))/(2*(1-lo))-F(5,6)
    # Sbar=U+1-c >=a*n. v totals <=Sbar+H. The endpoint lower denominators
    # U(y-i) are also >=a*n. A single exchange changes Sbar by <=2H.
    for n in range(n0,150001):
        f=H/(a*n)
        if f>=1:continue
        coef=(1+f)*(1/(1-f)+1/(1-f)**2)
        A=2*H*H+2*B*H+B2+2*coef*H*H
        if A<=gamma*base*a*a*n:break
    else:raise AssertionError('no cutoff')
    print('independent-divider rectangle + centered correction: B <=',ceil(10000*B)/10000,
          'H <=',ceil(10000*H)/10000,'B2 <=',ceil(10000*B2)/10000,
          'sufficient n >=',n,flush=True)
    return n
if __name__=='__main__':constants()
