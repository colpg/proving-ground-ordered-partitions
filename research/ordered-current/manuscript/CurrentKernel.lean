import Std

/- Kernel-checked pieces of the indexed-current argument; this file does
   not assert OrderHall.all_orders or hide the absent Markov formalization. -/
namespace IndexedCurrent

/-- Numerators after clearing the common positive probability denominator.
    Pair an excess death with a birth in the other chain and reserve a
    common-independent killing clock of rate 1/2. -/
theorem singleTagBudgets (unit left right : Nat)
    (h : left + right ≤ unit) :
    left + right + (unit - (left + right)) + unit = 2*unit ∧
    (unit - (left + right)) + unit ≥ unit := by omega

/-- Coupling residuals: unique removals can pair with common ones without
    increasing exchange distance. -/
theorem residualCharge (a b ri rj : Int) (hi : 0 ≤ ri) (hj : 0 ≤ rj) :
    a+b-min (a+ri) (b+rj) ≤ max a b := by
  cases Int.le_total (a+ri) (b+rj) with
  | inl h =>
    rw [Int.min_eq_left h]
    exact Int.le_trans (by omega : a+b-(a+ri) ≤ b) (Int.le_max_right a b)
  | inr h =>
    rw [Int.min_eq_right h]
    exact Int.le_trans (by omega : a+b-(b+rj) ≤ a) (Int.le_max_left a b)

/-- Comparison principle for a nonnegative generator written as finite bags
    of positive unit rates. At a maximal error its ordinary updates cost
    nothing; each signed excess term costs at most that error. -/
theorem listError (es : List Int) (M : Int) (h : ∀ z ∈ es, z ≤ M) :
    es.sum ≤ (es.length : Int)*M := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem noPositiveMax (err : Int) (kill neg : Nat) (ordinary signed : List Int)
    (hkill : neg < kill) (hs : signed.length = neg)
    (h0 : ∀ t ∈ ordinary, t ≤ 0) (he : ∀ t ∈ signed, t ≤ err)
    (eqn : (kill : Int)*err ≤ ordinary.sum + signed.sum) : err ≤ 0 := by
  have p := listError ordinary 0 h0
  have q := listError signed err he
  simp only [Int.mul_zero] at p
  rw [hs] at q
  by_cases h : 0 < err
  · have h' : (neg : Int) < (kill : Int) := by omega
    have hh := Int.mul_lt_mul_of_pos_right h' h
    omega
  · omega

/-- Exact arithmetic behind the last difficult finite case, with 47 holes.
    Scale s's excess and its adverse budget to denominator 282. -/
theorem criticalThreshold (s adverse extra : Int)
    (hshort : s ≤ 11 → adverse ≤ 124)
    (hlong : 12 ≤ s → adverse ≤ 141)
    (nonneg : 0 ≤ extra) (credit : 2*(s-4) ≤ extra) :
    adverse-extra ≤ 125 := by
  by_cases h : s ≤ 11
  · have := hshort h; omega
  · have := hlong (by omega); omega

/-- These two rational inequalities are independent of the proof search.
    The stronger rational bound is calculated by curvature.py. -/
theorem criticalNumeric :
    4230 < (2:Nat)*(120*45-1410-1589) ∧
    (14:Nat)*282 < 124*33 ∧ (492:Nat)*2 < 1000 := by decide

end IndexedCurrent
