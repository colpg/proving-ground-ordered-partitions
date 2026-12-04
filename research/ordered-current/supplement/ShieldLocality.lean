import Std

/- For actual ordered cut positions, the geometry required by the
two-guard method, uniformly in board size. Use 0,n as physical endpoints.
No hypotheses about sortedness, normalization or hull equivalence. -/
namespace ShieldLocality

def leftAt (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => max (if y < x then y else 0) (leftAt x ys)

def rightAt (n x : Nat) : List Nat → Nat
  | [] => n
  | y::ys => min (if x < y then y else n) (rightAt n x ys)

private theorem below (xs : List Nat) (g x : Nat) (hg : g ∈ xs) (h : g < x) :
    g ≤ leftAt x xs := by
  induction xs with
  | nil => simp at hg
  | cons a xs ih =>
    rcases List.mem_cons.mp hg with rfl | hh
    · simpa [leftAt,h] using (Nat.le_max_left g (leftAt x xs))
    · exact Nat.le_trans (ih hh) (Nat.le_max_right _ _)

private theorem above (n : Nat) (xs : List Nat) (g x : Nat) (hg : g ∈ xs) (h : x < g) :
    rightAt n x xs ≤ g := by
  induction xs with
  | nil => simp at hg
  | cons a xs ih =>
    rcases List.mem_cons.mp hg with rfl | hh
    · simpa [rightAt,h] using (Nat.min_le_left g (rightAt n x xs))
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hh)

private theorem rightLimit (n x : Nat) (xs : List Nat) : rightAt n x xs ≤ n := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

def between (x g y : Nat) := (x < g ∧ g < y) ∨ (y < g ∧ g < x)

/-- Insert a cut beyond a common occupied divider. Neither immediate
neighbor of x changes, including at a physical endpoint. -/
theorem endpoints_hidden (n x z g : Nat) (xs : List Nat) (hg : g ∈ xs)
    (h : between x g z) :
    leftAt x (z::xs) = leftAt x xs ∧ rightAt n x (z::xs) = rightAt n x xs := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · have hz : x < z := by omega
    have hn : ¬z < x := by omega
    have hs : rightAt n x xs ≤ z := Nat.le_trans (above n xs g x hg a) (by omega)
    simp [leftAt,rightAt,hz,hn,Nat.min_eq_right hs]
  · have hz : z < x := by omega
    have hn : ¬x < z := by omega
    have hs : z ≤ leftAt x xs := Nat.le_trans (by omega : z ≤ g) (below xs g x hg b)
    simp [leftAt,rightAt,hz,hn,Nat.max_eq_right hs,Nat.min_eq_right (rightLimit n x xs)]

/-- Any function of the two genuine neighbor lengths, including the inverse
binomial deletion rate. This theorem does not assume cancellation of rates. -/
def gapLaw {α : Type} (f : Nat → Nat → α) (n x : Nat) (xs : List Nat) :=
  f (x-leftAt x xs) (rightAt n x xs-x)

theorem hidden {α : Type} (f : Nat → Nat → α) (n x z g : Nat) (xs : List Nat)
    (hg : g ∈ xs) (h : between x g z) :
    gapLaw f n x (z::xs) = gapLaw f n x xs := by
  obtain ⟨ha,hb⟩ := endpoints_hidden n x z g xs hg h
  simp only [gapLaw,ha,hb]

theorem swap {α : Type} (f : Nat → Nat → α) (n x u v : Nat) (xs : List Nat) :
    gapLaw f n x (u::v::xs) = gapLaw f n x (v::u::xs) := by
  simp only [gapLaw,leftAt,rightAt]
  rw [Nat.max_left_comm (if u<x then u else 0) (if v<x then v else 0),
      Nat.min_left_comm (if x<u then u else n) (if x<v then v else n)]

/-- For every potential death site x, throughout the four corners its rate
is independent of v in both rows, or independent of u in both columns.
Thus surplus-event supports for u and v are disjoint for any board, not just
for the small boards in the executable rectangle check. -/
theorem rectangle {α : Type} (f : Nat → Nat → α) (n x u v c d : Nat) (xs : List Nat)
    (hc : c ∈ xs) (hd : d ∈ xs) (h₁ : u < c) (h₂ : c < d) (h₃ : d < v) :
    (gapLaw f n x (v::xs) = gapLaw f n x xs ∧
      gapLaw f n x (u::v::xs) = gapLaw f n x (u::xs)) ∨
    (gapLaw f n x (u::xs) = gapLaw f n x xs ∧
      gapLaw f n x (u::v::xs) = gapLaw f n x (v::xs)) := by
  by_cases h : x ≤ c
  · have sep : between x d v := Or.inl ⟨by omega, h₃⟩
    exact Or.inl ⟨hidden f n x v d xs hd sep,
      (swap f n x u v xs).trans (hidden f n x v d (u::xs) (by simp [hd]) sep)⟩
  · have sep : between x c u := Or.inr ⟨h₁, by omega⟩
    exact Or.inr ⟨hidden f n x u c xs hc sep,
      hidden f n x u c (v::xs) (by simp [hc]) sep⟩

/-- A jump to a nearest occupied neighbor cannot pass an intact guard. -/
theorem handoff (xs : List Nat) (mark newMark guard : Nat) (hg : guard ∈ xs)
    (nearest : ∀ t ∈ xs, ¬between mark t newMark) :
    (mark < guard → newMark ≤ guard) ∧ (guard < mark → guard ≤ newMark) := by
  have h := nearest guard hg
  unfold between at h
  omega

end ShieldLocality
