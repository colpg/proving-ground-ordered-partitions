import Std

/- A finite, strict Dirichlet comparison for the rectangle coupling. All
rates multiply by a fixed integer to give transition bags; all function
values also clear a common denominator. No probability library, axioms,
or assumptions about an ambient ordering of the states. This does not
construct the specific four-mask joint transitions for the Colony theorem. -/
namespace ShieldDirichlet
variable {α : Type}

def tot (xs : List α) (f : α → Int) := (xs.map f).sum

private theorem maxFrom (base : α) (xs : List α) (f : α → Int) :
    ∃ m, ∀ t, t = base ∨ t ∈ xs → f t ≤ f m := by
  induction xs with
  | nil =>
    refine ⟨base, ?_⟩
    intro t h
    obtain rfl : t = base := by simpa using h
    exact Int.le_refl _
  | cons a xs ih =>
    obtain ⟨m, h⟩ := ih
    by_cases ha : f a ≤ f m
    · refine ⟨m, ?_⟩
      intro t ht
      rcases ht with h₁ | h₂
      · exact h t (Or.inl h₁)
      · rcases List.mem_cons.mp h₂ with rfl | hh
        · exact ha
        · exact h t (Or.inr hh)
    · have hm : f m ≤ f a := by omega
      refine ⟨a, ?_⟩
      intro t ht
      rcases ht with h₁ | h₂
      · exact Int.le_trans (h t (Or.inl h₁)) hm
      · rcases List.mem_cons.mp h₂ with rfl | hh
        · exact Int.le_refl _
        · exact Int.le_trans (h t (Or.inr hh)) hm

private theorem sumMax (xs : List α) (f : α → Int) (M : Int)
    (h : ∀ t, f t ≤ M) : tot xs f ≤ (xs.length : Int)*M := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    have := h a
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_succ, Int.add_mul, Int.one_mul] at *
    omega

private theorem subTotal (xs : List α) (f g : α → Int) :
    tot xs (fun s => f s-g s) = tot xs f-tot xs g := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    omega

private theorem negTotal (xs : List α) (f : α → Int) :
    tot xs (fun s => -f s) = -tot xs f := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    omega

/-- Killing events take the process to a cemetery with zero boundary error,
so its D-jump uniformized row leaves strictly fewer than D terms in the bag.
No reachability premise on the interior states is needed. -/
theorem dirichlet (states : List α) (covers : ∀ t, t ∈ states)
    (inside : α → Prop) (next : α → List α) (D : Nat) (err : α → Int)
    (absorb : ∀ s, inside s → (next s).length < D)
    (ineq : ∀ s, inside s → (D : Int)*err s ≤ tot (next s) err)
    (boundary : ∀ s, ¬inside s → err s ≤ 0) (s : α) : err s ≤ 0 := by
  obtain ⟨m, hm⟩ := maxFrom s states err
  have biggest : ∀ t, err t ≤ err m := fun t => hm t (Or.inr (covers t))
  suffices err m ≤ 0 from Int.le_trans (biggest s) this
  by_cases active : inside m
  · by_cases positive : 0 < err m
    · have ha := absorb m active
      have hlen : ((next m).length : Int) < (D : Int) := by omega
      have strict := Int.mul_lt_mul_of_pos_right hlen positive
      have h₁ := ineq m active
      have h₂ := sumMax (next m) err (err m) biggest
      omega
    · omega
  · exact boundary m active

/-- If d is the alternating potential and b is a nonnegative-reward
supersolution on the joint state, then -b ≤ d ≤ b everywhere. At a
one-guard terminal state b can be its enclosing-gap width; at a reserved
kill d = b = 0 and the zero cemetery term can be left out. -/
theorem shield (states : List α) (covers : ∀ t, t ∈ states)
    (inside : α → Prop) (next : α → List α) (D : Nat) (d b : α → Int)
    (absorb : ∀ s, inside s → (next s).length < D)
    (harmonic : ∀ s, inside s → (D : Int)*d s = tot (next s) d)
    (barrier : ∀ s, inside s → tot (next s) b ≤ (D : Int)*b s)
    (boundary : ∀ s, ¬inside s → -b s ≤ d s ∧ d s ≤ b s)
    (s : α) : -b s ≤ d s ∧ d s ≤ b s := by
  have upper (f : α → Int)
      (hf : ∀ t, inside t → (D : Int)*f t = tot (next t) f)
      (hb : ∀ t, ¬inside t → f t ≤ b t) : f s ≤ b s := by
    have he := dirichlet states covers inside next D (fun t => f t-b t) absorb
      (fun t ht => by
        rw [subTotal, Int.mul_sub, hf t ht]
        have := barrier t ht
        omega)
      (fun t ht => by have := hb t ht; omega) s
    omega
  constructor
  · have hn := upper (fun t => -d t)
      (fun t ht => by rw [negTotal, Int.mul_neg, harmonic t ht])
      (fun t ht => by have := (boundary t ht).1; omega)
    omega
  · exact upper d harmonic (fun t ht => (boundary t ht).2)

end ShieldDirichlet
