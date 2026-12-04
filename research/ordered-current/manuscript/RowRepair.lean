import Std

/- Finite row conservation and positivity of the mean-subtracted upper
potential correction. Integer form after clearing all denominators.
This is not, and must not be submitted as, the all-orders theorem. -/
namespace RowRepair
variable {α : Type}

def total (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem linear (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem negative (xs : List α) (f : α → Int) :
    total xs (fun x => -f x) = - total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem times (xs : List α) (f : α → Int) (a : Int) :
    total xs (fun x => a*f x) = a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *
    rw [ih]

theorem constant (xs : List α) (v : Int) :
    total xs (fun _ => v) = (xs.length : Int)*v := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_succ, Int.add_mul, Int.one_mul] at *
    omega

theorem positive (xs : List α) (f : α → Int) (hf : ∀ z ∈ xs, 0 ≤ f z) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have h := ih (fun z hz => hf z (List.mem_cons_of_mem x hz))
    have hx := hf x (by simp)
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

def edge (xs : List α) (p φ : α → Int) (y : α) : Int :=
  (xs.length : Int)*p y + ((xs.length : Int)*φ y + -total xs φ)

theorem rowConserved (xs : List α) (p φ : α → Int) :
    total xs (edge xs p φ) = (xs.length : Int)*total xs p := by
  unfold edge
  rw [linear, linear, times, times, constant, Int.mul_neg]
  omega

theorem edgeNonnegative (xs : List α) (p φ : α → Int) (y : α)
    (h : ∀ z ∈ xs, φ z - φ y ≤ p y) : 0 ≤ edge xs p φ y := by
  have bound := positive xs (fun z => (p y + φ y) + -φ z)
    (fun z hz => by have := h z hz; omega)
  rw [linear, constant, negative, Int.mul_add] at bound
  unfold edge
  omega
end RowRepair
