# Uniform local estimates and a small explicit cutoff

A refinement of INDEX-CURRENT.md. The probabilistic argument is a research
proof, not formal verification. The finite tables and all cutoff arithmetic
have independent exact rational checks. This document is also intended to
specify precisely what would need formalization.

**Local box for a tagged cut.** Write A=min(C,a), B=min(C,b) for the two
gap lengths next to a hypothetical tagged cut, and compare its stationary
gradient with two symmetric arrays L(A,B),H(A,B). In the gradient equation
of INDEX-CURRENT.md, the births which change L sum to
sum_{s=1}^{A-1}[L(s,B)-L(A,B)] on the left and analogously on the right.
This is valid even for unbounded actual a: later birth positions have
identical capped value. An old left neighbor, with exterior gap d, supplies
R(d,a)[L(min(C,a+d),B)-L(A,B)] and the signed term
-[R(d,a)-R(d,a+b)]H(min(C,d),min(C,a+b)). An endpoint supplies zero.
Combine these with 1-(1+r_i)L. For an upper comparison exchange L,H and
reverse the inequality. The stationary maximum principle proves the
enclosures if the lower residual is nonnegative and the upper nonpositive:
at a maximal violation the adverse contribution from all opposite-sign
gradients is <=b_i times the violation, versus diagonal damping 1+r_i>b_i.
The checker bounds each R(s,t) by [0,1/binom(S+T,S)] if an argument is
only lower-bounded, else evaluates exactly. It takes the min/max over each
neighbor separately. This overestimates error; it never omits an actual
neighbor. The 14-by-14 table in gapbox-14.json passes all rational sign
tests. It gives .51713167<=g<=.82038819 at **every** order. Discovery can
use iterative floating point; replay is exact and contains no optimizer.

**Two marks.** For i,z missing from a common configuration C, couple the
four masks C,C+i,C+z,C+i+z in a rectangle. As long as two common occupied
sites strictly separate the two tags, apply the one-disagreement coupling
of INDEX-CURRENT.md for each tag simultaneously across the two values of
the other bit. This is consistent: no site's deletion rate depends on both
tags (the two bounding neighbors of a tag are its only possible targets),
their excess-event sets are disjoint, common clocks move the unaffected
sites identically, and tag-specific clocks can each reserve an independent
half-rate coalescence. A swap may reverse roles in that coordinate; the
four sets remain a rectangle. If either tag dies, the alternating sum is
zero henceforth. Before interaction the alternating sum of K is zero
pointwise. At a stopping time with one guard left, the absolute remaining
alternating potential is at most w1=max(H(A,B)-L(A,B)), since toggling
one bit has left the other bit's two enclosing gap lengths unchanged.
This use of locality would be invalid if there were no remaining guard.

Start with the outermost two of r>=2 initially occupied separators as
guards. While both survive, no tag can cross either. Wait for the first
of their two potential death clocks, an Exp(1) wait. At that instant
a tag can at most jump *onto* the expired guard, and the other is still
common and strictly between the tags. Replace the expired guard from the
same side using fresh dividers which were strictly inside the two old
guards; all such sites were common, and have independent dominating
birth/death envelopes (lower bounds on occupancy). Inspect their clocks
only as needed, skipping an off-envelope rather than assuming a real
vacancy. The retained guard's residual life is again Exp(1/2). No fresh
site's clocks were used to choose the inspection order/time: the artificial
guard procedure uses only previously inspected clocks, never the actual
state, and can be generated independently of the two reserved death clocks.
Other coalescences only improve this bound. The process ends when no new
guard is available; one guard still separates the tags. With one retained
guard, m unexamined candidates and time t, the Laplace bound on termination,
discounted at joint killing rate 1, is the polynomial U_m(x), x=exp(-3t/2).
Here U_0=1 and p(t)=2/3+x/3 is the independent envelope probability:

    U_m(x)=(1-p)U_{m-1}(x)+p integral_0^inf exp(-2w) U_{m-1}(x exp(-3w/2))dw.

Each polynomial coefficient of degree j in the integral is multiplied by
1/(2+3j/2). Start with r-2 fresh candidates after the first guaranteed wait;
P_r, the survival bound, is integral exp(-2w) U_{r-2}(exp(-3w/2))dw.
P_1=1. Uniformly P_r<= (1/2)(2/3)^(r-2): conditional envelope success
>=2/3 at every fresh site, and a successful site costs an independent wait
with discount 1/2. This bound follows recursively even though success
probabilities depend on elapsed time. Stopping the finite Poisson solutions
or integrating the four Markov semigroups therefore gives
|Delta_z g_i|<=w1 P_r for r>=1. A simpler independent cross-check: wait
until at most one of the original r dividers has not rung. The penultimate
order statistic of r iid half-rate exponentials has Laplace transform
6/((r+1)(r+2)) at 1. two_marks.py uses this weaker estimate.

**Local variation of v and its mixed derivative.** When adding z splitting
a+b, its own v and the two immediately neighboring occupied sites have
explicit intervals from the box: own [rL,rH], left new [R(d,a)L(d,a),
R(d,a)H(d,a)] minus old [R(d,a+b)L(d,a+b),R(d,a+b)H(d,a+b)], right
analogous. Take rigorous truncated minima (including missing neighbors)
and maxima. Let mn,pl bound their *signed* sum, and ab their l1 sum.
For each farther occupied site with r>=1 common dividers the raw R does
not change. Its absolute variation is at most

    J_r=max_{A,B} [min(H(A,B)-L(A,B),w1 P_r)/binom(A+B,A)].

There is at most one such site per r per side. Put K_s=sum_{r>=s}J_r.
Then full l1 variation B<=ab+2K_1; the signed jump Delta_i V is in
[c-H,c+H], c=(mn+pl)/2, H=(pl-mn)/2+2K_1. These H,B are numbers,
not the local box function or the block cap. For the mixed derivative
of V at i,z with r intervening occupied sites use 2H, or if r>=2 split
the *sources* of V at a middle divider, assigning that divider to the
side with fewer barriers. The two half-lines have at least floor(r/2)
and ceil(r/2) intervening dividers to their respective farther origins;
two variations on each half cost <=2(K_floor+K_ceil). With at most two
occupied i per r, summing these minima bounds the mixed l1 variation B2.
The verifier uses 48 explicit distances then the geometric tail above.

**Centering the exact rank correction.** On x->y we have
V(y)-U(x)=k-m+Delta_i V. Hence outside |k-m+c|<=H the raw current
already matches the correct side. For the rest set S=U(y)+1-c,
d_i=Delta_i V-c. Then S-d_i=U(y-i), |d_i|<=H and

    h=1+(k-m+c)/S+sum_i v_i[1/(S-d_i)-1/S].

Across upper exchanges |Delta S|<=2H (K is constant, difference of two
signed V jumps). The mixed-gradient difference of d_i sums to <=2B2, each
common factor v_i<=vmax=max R(A,B)H(A,B). Since a=purely numerical
lower bound on U/n on both ranks, S>=an (0<=c<=1), the segment denominators
are >=an. With f=H/(an), C_f=(1+f)[1/(1-f)+1/(1-f)^2], Section 4 of
INDEX-CURRENT.md now gives

    Lip(h)<=[2H^2+2BH+2 vmax B2+2 C_f H^2]/(an)^2.

The minimum row probability is at least min(g)/(max(g)(1-lo)n).
For n>=500 the exterior rational slopes suffice outside
lo=.720<=k/n and (k+1)/n<=.724=hi, so a=min(g)(1-hi); no mean/mode
approximation is needed to locate the strip. Use contraction
gamma>=(lo-1/500)/(2(1-lo))-5/6. The sufficient positivity comparison
is monotone in n; shields.py finds its first integer by exact bisection.
For C=14 the respective upper enclosures are B<=1.05222,H<=.75787,
B2<=13.98739,vmax<=.33734. Thus n>=706 suffices by this calculation.
All dates and cutoffs concern this research argument, not a hosted judgement.
