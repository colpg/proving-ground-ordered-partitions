import Std

namespace DiscreteRepair

/-- Summing pointwise upper bounds for future potential differences at a
maximizing edge, with an integer Lipschitz factor M. Rational jump rates
are repeated entries after clearing their common denominator. -/
theorem sumBound (xs : List (Int × Int)) (M : Int)
    (h : ∀ p ∈ xs, p.1 ≤ M*p.2) :
    (xs.map Prod.fst).sum ≤ M*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have ha := h p (by simp)
    have hb := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

/-- Discrete generator comparison. N is the common jump denominator,
C is the guaranteed decrease of total exchange distance, and L is the
right side of the Poisson equation at the maximizing edge. -/
theorem poissonEdge (xs : List (Int × Int)) (M N C L : Int)
    (hn : 0 ≤ M) (hpoint : ∀ p ∈ xs, p.1 ≤ M*p.2)
    (curvature : (xs.map Prod.snd).sum ≤ N-C)
    (poisson : M*N-(xs.map Prod.fst).sum ≤ L) : M*C ≤ L := by
  have ha := sumBound xs M hpoint
  have hb := Int.mul_le_mul_of_nonneg_left curvature hn
  rw [Int.mul_sub] at hb
  omega

/-- The centered occupancy bit, scaled by 3. The clock rates have been
multiplied by 2, so the eigenvalue is -3 rather than -3/2. -/
def centered (x : Bool) : Int := if x then 1 else -2
def flipRate (x : Bool) : Int := if x then 1 else 2
theorem bitEigen (x : Bool) :
    flipRate x*(centered (!x)-centered x) = -3*centered x := by
  cases x <;> decide

def prodC : List Bool → Int
  | [] => 1
  | a::xs => centered a * prodC xs

/-- The independent-site generator on the multilinear product observable.
The recursion is the sum of coordinate contributions (product rule for
generators which update exactly one coordinate at a time). -/
def derivC : List Bool → Int
  | [] => 0
  | a::xs => (flipRate a*(centered (!a)-centered a))*prodC xs + centered a*derivC xs

theorem tensorEigen (xs : List Bool) :
    derivC xs = (-3*(xs.length : Int))*prodC xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [derivC, bitEigen, ih, prodC, List.length_cons, Int.natCast_succ]
    grind

end DiscreteRepair
