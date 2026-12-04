# Indexing by occupied dividers: a quantitative eventual Sperner argument

Research proof, 4 December 2026. The universal Lean theorem is **not** proved.
Work with compositions of n encoded by a cut set x in 1,...,n-1. Write
K=1+|x|, w=n!/product(gap factorials), m=sum(wK)/sum(w), and R_j=sum_{K=j}w.
The orbit of each cut mask contains w labelled ordered partitions. Splitting
edges between two such orbits are biregular; any adequate weighted mask flow
lifts, by uniform distribution over the edge orbit, to labelled Hall.

## 1. An increasing current, despite non-attractive deletion rates

Insert a missing cut at rate 1. At an occupied cut with adjacent lengths a,b
delete at rate r=R(a,b)=1/binom(a+b,a); this is reversible for w. Adding i
only raises the rates of its two neighboring old occupied cuts. The sum b_i
of these nonnegative rises b_il is bounded by

    [R(d,a)-R(d,a+b)]+[R(d',b)-R(d',a+b)] <= 1/2,   9 b_i+4r_i <=5.

Omit terms at endpoints. For a,b>=3 bound the two summands by 1/4 each;
for min(a,b)=2 and max>=5 by 1/3+1/6. For a=1,b>=9 the first summand
is at most max(1/2-1/(b+2),1/3), the other at most 1/(b+2)
(if d'=1 compute its difference; if d'>=2 use R(2,b)). The remaining
finite small sides and 9b+4r when binom<8 are checked by indexbounds.py;
it enumerates exterior lengths <=40 and bounds all larger lengths by 1/42.

Let -Lu=K-m, g_i(x)=u(x+i)-u(x), independent of its own bit. Differentiate
the heat equation for the potential integrated up to t. The gradient ODE is
g'_i=1-(1+r_i)g_i+L^{i+}g_i-sum_l b_il g_l(x-l), using rates for the
other coordinates of the larger mask in L^{i+}. Indeed the extra deletion at
l contributes the smaller configuration's negative gradient at l. With zero
initial condition the box [0,1] is invariant by the maximum principle. At a
stationary minimum this gives g>=(1-b_i)/(1+r_i)>=4/9. Set u_i=g_i on
absent sites, v_i=r_i g_i on occupied sites, zero otherwise. Their sums U,V
satisfy U-V=m-K and w(x)u_i(x)=w(x+i)v_i(x+i).

## 2. A single disagreement and occupied barriers

Couple two copies differing at i (smaller C, larger C+i). Common births at
other holes and common deaths at old rates r_l(C). Pair the extra deletion
at old neighbor l in the larger mask *with a birth of i in the smaller*,
at rate b_il. The two copies now disagree only at l, with their roles
reversed. Larger-only death of i at r_i or smaller-only birth of i at
1-b_i gives coalescence. This has exactly the specified marginals and
never branches. Reserve a state-independent clock of rate 1/2 from the
last coalescence rate. Equivalently construct projected paths without
this clock and stop the discrepancy at its independent first ring.

Implementation for the proof: independent rate-one potential births and
rate-1/2 potential deaths (with auxiliary uniform marks) at each common
site supply its ordinary and its excess rates. While a site is discrepant
its private rates can be supplied separately. A fresh, initially common
occupied site's independent envelope, set to one at each birth and zero
at each potential death, is a lower bound on occupancy until first visit.
A permanently occupied common divider prevents the discrepancy reaching
its farther side: an excess event can only move it to a nearest occupied
neighbor. An excess event targeting that divider is itself a potential
death there. Coalescence without a jump does not propagate disagreements.

For s initially common occupied dividers strictly between z and a target
half-line, let I(s) bound the time integral of the expected number of far
disagreements starting from a flip at z. A conservative calculation uses
slabs of duration T. Starting with the remaining sites beyond the current
barrier, inspect the next fresh site. Independently of already-inspected
clocks, its envelope is on at slab start and it has no potential death in
that slab with probability at least p=(2/3)exp(-T/2). If successful it
protects this slab; use fresh sites in the next slab. If not, inspect
another site this slab. A far difference in slab j (numbered from zero)
therefore requires at most j successes in s trials; conditional success
probabilities >=p dominate a binomial by independent thinning. Multiplying
by exp(-t/2) for survival and summing slabs gives the particularly simple
bound I(s)<=2[1-p(1-exp(-T/2))]^s. T=log(4) gives 2(5/6)^s.

There is an even simpler continuous version. Starting at time T_0=0,
inspect the next divider's envelope at T_j; if it is on, wait until its
next potential death, otherwise do not wait. Call the new time T_{j+1}.
The discrepancy cannot cross the first j dividers strictly before T_j.
The waiting times inspect disjoint private clocks, not the real occupied
process, and are independent of the global killing clock. Given T_j=t the
next envelope is on with probability 2/3+exp(-3t/2)/3 and its residual
death time is exponential of rate 1/2. Consequently, for A_j(a)=E exp(-aT_j),

    A_0(a)=1;
    A_{j+1}(a)=[1-(2/3)c] A_j(a) -(c/3) A_j(a+3/2), c=a/(a+1/2).

In particular I(s)<=2 A_s(1/2)<=2(2/3)^s. Immediately after the last
actual wait the discrepancy is still not strictly beyond the waited-for
divider: it can at most jump *onto* it at that potential death. Subsequent
zero waits do not change its location. Starting at z also has this property
if all waits are zero. Thus a strict far hit requires a further discrepancy
jump after T_s. Its total rate is at most 1/2 while the independent kill
rate is 1/2, so its chance before kill is at most 1/2 (use thinning, the
strong Markov property and ignore other coalescences). Remaining occupation
after a hit is at most 2 in expectation. We may use I(s)<=A_s(1/2) for
strict far sets not containing z. The weaker bound requires no last-jump
observation. For clarity: rates and kernels here are for fixed finite n,
so all stopped-process and integration operations are bounded or integrable.

## 3. Two spatial derivative estimates

Write u=sum_h int(P_t X_h-E X_h)dt plus a constant, where X_h is the bit
at physical site h. For i,z separated by r common occupied dividers,
partition source sites h by a midpoint of these dividers, placing at least
floor(r/2) strictly intervening dividers between each half and its farther
origin (when r even put the dividing threshold *between* the two middle
dividers). Differentiate first at the far origin for the two settings of
the near bit; on the other side reverse the differentiation. This gives

    |Delta_z g_i| <= G(r)=min(5/9, 4 I(floor(r/2))).

For r=0 the trivial 5/9 suffices. For r>=2 the half-lines to which the
stronger estimate is applied exclude their initial origin. The estimates
are uniform in settings of the other bit. On flipping z, the own v changes
by <=1/2, raw deletion rates at other sites by <=1/2 in total. The
remaining variation at each old occupied site is <=G(r)/2, with at most
one site per r on each side. Hence the l1 variation of the entire down
rate vector is <=B=1+sum_{r>=0}G(r). Its one-sided variation at sites
with >=s>=1 intervening dividers is <=(1/2)sum_{r>=s}G(r); no raw
deletion rate there changes. The jump d_i=Delta_i U=Delta_i V-1 satisfies
|d_i|<=D=B+1. For the mixed derivative of d_i again split the *source
locations of v* halfway; at each far half-line use the preceding one-sided
bound twice. For s=floor(r/2)>=1 this yields 2 sum_{l>=s}G(l); always
2B suffices. Summing over occupied i different from z (own derivative zero)
gives a uniform mixed variation B2<=8B+8 sum_{r>=1}r G(r): at most four
sites for each floor(r/2), with the first four costing 2B each.

## 4. From these constants to exact Hall, not approximate Hall

On a coarse-to-fine edge x->y the identity U-V=m-K shows U(x)>=V(y)
if k+1<=m-D, and V(y)>=U(x) if k>=m+D. Normalize respectively the
coarse or fine rows, which are positive whenever the corresponding rank
has edges. These are actual smaller-side matchings. Only |k+1-m|<=D+3
remains. By Rossi, Thm 1.1 (arXiv:2611.34537) and Darroch's mean-mode
bound for the real-rooted ordered Stirling rank polynomial, for n>=100000
and D<=50 both ranks lie between .715n and .74n (use the two Rossi
endpoints, enlarge by 2, then D+4). Consequently e=n-k, S=U(y) and
every contributing U(y-i) are >=s0=.115n for the two U values, and
P(x,y)=g_i(x)/U(x)>1.55/n since U(x)<=e<=.285n.

Incoming density h(y)=sum_i v_i(y)/U(y-i) has upper-rank mean
a=R_k/R_{k+1}. Exactly, at K(y)=k+1,

    h=1+(k+1-m)/S + sum_i v_i [1/(S-d_i)-1/S].

Use the reversible exchange generator G on the upper rank: remove at r_i
then reinsert at a uniform one of e holes. For neighbors C+i,C+j couple
common removals at rates r_l(C). After common removal match all common
holes, and match the two exceptional ones to coalesce with probability
1/e. The common rate sum is >=(k-1)/2-e/3 by
1/2-R(a,b)<=(a+b-2)/6. On each side residual rates total q_i=r_i+b_i.
Couple any residual pairs at rate min(q_i,q_j), leaving the rest solitary.
Common-hole pairing does not increase the distance after two removals.
For a solitary common (respectively unique) removal the adverse drift
is at most 1 (respectively 0). Relative to adding those charges, every
paired removal saves at least one: unique/unique coalesces, unique/common
leaves distance <=1, common/common <=2. The extra drift thus is at most
b_i+b_j-min(q_i,q_j)<=1/2. By uniformization and the triangle inequality
along slice geodesics the exchange Lipschitz contraction rate is
gamma>=(k-1)/(2e)-5/6>=2/5.

Across one upper exchange, |Delta S|<=2D, sum|Delta v|<=2B and
sum_common|Delta d_i|<=2B2 (use the intermediate C). For
F=1/(S-d)-1/S on the segment interpolating the two endpoints for each
*common* i, |partial_d F|<=1/s0^2. Separate unequal weights first:
their charge is <=2BD/s0^2 since |F|<=D/s0^2. Write f=1/200.
Throughout, D,(D+3)<=f s0, S-d>=(1-f)S and
sum min(v_i,v'_i)<=min(S,S')+D+3<=(1+f)S. Therefore

    sum min(v_i,v'_i)|partial_S F|
    <=(1+f)D[1/(1-f)+1/(1-f)^2]/s0^2 <=2.04D/s0^2.

Each min v_i<=1/2, so the mixed-difference cost is B2/s0^2. Combining
with the derivative of the leading term yields

    Lip(h) <= [2D(D+3)+2BD+B2+4.08D^2]/(.115n)^2.

Solve -G phi=a-h with zero mean via the finite semigroup. Then
Lip(phi)<=Lip(h)/gamma. The adjusted current

    w(x)[P(x,y)+phi(y)-average_{z child of x}phi(z)]

has exact row w(x), column a w(y) by reversibility, and is nonnegative
whenever Lip(phi)<=1.55/n. Orbit lifting and consecutive smaller-side
Hall matchings then give W_n=max_j R_j. The slab computation already
gives B<=24, B2<=4153, D<=25, and n>=1,135,000 suffices. The continuous
barrier and alternate exact constants can be checked separately; neither
the argument nor its arithmetic are a machine-checked all-orders proof.
