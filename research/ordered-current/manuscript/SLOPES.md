# Rational certificates for practical matching slopes

These certify, rather than numerically fit, two Rossi-type edge rules.
They sharpen the practical coverage for a particular finite order:

* genuine upward matching if 104k+46 <= 75n;
* genuine downward matching if 357572(k-1) >= 257935(n-1).

For a split into a,b set b(a,b) to the tabulated symmetric up-score,
and v(a,b)=b(a,b)/binom(a+b,a) to the down-score. The two rank
directions use different tables. For untabulated a+b>S, b=1 in the
up table and 0 in the down table. Let Q(s)=sum_{a+b=s} b(a,b);
the total upward score at a cut mask is U=sum Q(s) over its blocks;
the downward score V is the sum of v over neighboring pairs. The
edge sums obey detailed balance with the actual mask weights.
Let H(s)=(s-Q(s))/2; it is constant on s>S in the up case and grows
linearly there in the down case.

Up table: with c=104/75 the coefficients give v(a,b)<=c-H(a)-H(b),
H(s)<=52/75, Q(s)>0 for s>=2, and Q(a+b)-Q(a)-Q(b)>=58/75.
Thus at an upper vertex y with k+1 blocks,
V(y)<=U(y)+ck-n+H(first)+H(last). For x=y-i,
U(x)>=U(y)+58/75>=V(y) under the stated threshold. Normalize the
positive coarse row by U(x); the upper vertex gets at most unit load.
When either pair argument exceeds the support, the RHS c-H(a)-H(b)
is nonnegative since H<=52/75; the remaining v (not zero) obeys
v(a,b)<=v(S+1,b) for a>=S+1, and the RHS is constant in that a.

Down table: c=357572/257935, v(a,b)>=c-H(a)-H(b), H(s)>=1/2,
and V cannot decrease on splitting. Then at every lower vertex x,
V(x)>=U(x)+c(k-1)-n+H(first)+H(last)>=U(x). For every upper
neighbor y, V(y)>=V(x)>=U(x). The same bound applied at y itself
gives V(y)>=c>0, so normalizing fine rows is legitimate. Outside
the finite support all v touching an oversized argument are zero
and the pair RHS can only decrease as that argument grows; if the
old merged block has size>S its incident v were zero, so its split
does not decrease V. Pairs, endpoint terms and positivity are checked
by rational arithmetic in slopes.py, including the minimum up loss.

Run: python3 slopes.py verify up:8 down:10. The shorter support tables
are included for comparison; none of these direction thresholds covers
every central comparison. This verifies the advertised numerical slopes
of Rossi's preprint for these concrete rules; the eventual proof in
CENTER.md does not require them.
