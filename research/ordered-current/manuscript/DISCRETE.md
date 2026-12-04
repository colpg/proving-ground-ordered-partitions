# Formalization route without stochastic calculus

All processes in this proof have finitely many physical sites at fixed n,
every jump rate is rational, and every probabilistic bound used in the
final four-gap proof has a finite rational formulation. Here is the intended
route to the goal's Std-only Lean toolchain. This is a simplification of the
proof, not a claim that all these translations have already been formalized.

1. For a finite connected graph with reversible positive rational weights,
   write the generator as a rational matrix L with row sums zero. A maximum
   principle gives ker L=constants (at a maximizing state all neighbors
   must also maximize). Reversibility puts the image in the weighted
   zero-mean subspace; equality follows by rank-nullity. Both Poisson
   solutions used here therefore exist over the rationals. Alternatively
   fix one coordinate, use the strict Dirichlet maximum principle to
   invert the principal minor, and use weighted zero mean in the omitted
   equation. The four-gap lower and upper barriers follow using the
   stationary maximum principle directly; no limiting gradient evolution
   is needed.
2. At an upper exchange y,z attaining the oriented maximum L0 of
   phi(y)-phi(z), the difference of the two generator values is the sum,
   over coupled jump outcomes, of rates times
   [phi(y')-phi(z')-L0]. Each new difference is <=L0 times its exchange
   distance (walk a shortest path). The coupled drift estimate gives
   Gphi(y)-Gphi(z)<=-gamma L0. The equation -Gphi=a-h therefore gives
   gamma L0<=Lip(h) without mixing times, semigroups or an integral.
3. Use independent envelope bits with generator M: birth rate 1 and
   death rate 1/2. A centered bit X-2/3 is an eigenfunction of M with
   eigenvalue -3/2. Products of j different centered bits have eigenvalue
   -3j/2 since the generator is a sum over individual coordinates. During
   a wait with two live guards the total guard-expiry rate is 1 and the
   combined reserved tag-kill rate is 1. The stopped continuation operator
   is **D=(2I-M)^(-1)** on the remaining fresh envelope bits: from each
   state the live generator updates the bits, either guard expiry passes
   control (total rate 1), and either tag kill ends with value zero.
   Accordingly D multiplies the degree-j centered component by
   1/(2+3j/2), precisely the factor used by guard_probs. The two possible
   expired sides give the same symmetric continuation expectation on fresh,
   independent sites. More explicitly, evaluate the unique multilinear
   function under an iid product measure with parameter 2/3+x/3. Its degree-j
   centered component evaluates to a multiple of x^j, even when its
   individual monomials have different coefficients. Testing a fresh bit
   combines skip and wait with probabilities 1-p and p; x=1 is the
   all-occupied initial state. This is the polynomial recurrence in
   SHIELDS.md, with only rational operations. Comparing the recursion to
   the uniform bound for any product parameter p>=2/3 gives the stated
   geometric tail. For an explicit verification of that bound one can
   equivalently use the Markov matrix at a geometric number of steps or
   the independent-exponential clock construction in SHIELDS.md.
4. For the rectangle coupling keep four mask coordinates, individual
   envelope bits, the two live guard positions, a list of fresh sites
   and tag signs; all are finite at fixed n. Clear the clock denominators
   and uniformize with a common integer rate. Until a boundary event,
   the alternating sum of the four Poisson potentials is harmonic:
   its drift is the alternating sum of -(K-m), identically zero on a
   rectangle. This identity uses the marginal generators, not independence
   of the four actual masks. At a tag coalescence it is zero. At the last
   guard expiry with no replacements the remaining guard gives the
   same-neighbor bound w1. The Dirichlet comparison principle bounds
   the absolute value by w1 times the artificial guard-survival probability
   of step 3. The reserved kill makes the interior comparison strict
   on the active states; instantaneous guard selection can instead be
   implemented as a deterministic transition with a strictly decreasing
   finite list. The fresh-bit procedure is independent of unsampled
   clocks; it never tests the real configuration to select a new guard.

Thus even the infinite-range argument is a uniform theorem about a
parameterized family of finite matrices, with two fixed small rational
certificates. The main outstanding engineering is the sound encoding and
composition of these finite-state arguments, not experimental inference.
