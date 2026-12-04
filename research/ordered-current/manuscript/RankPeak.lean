import Std

namespace OrderedRankProof

def rank : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | n+1, k+1 => (k+1) * (rank n k + rank n (k+1))

def LC (r : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → r i * r (j+1) ≤ r (i+1) * r j

theorem sumLC {r : Nat → Nat} (lc : LC r) :
    LC (fun k => r k+r (k+1)) := by
  intro i j hij
  by_cases e : i=j
  · subst j; simp [Nat.mul_comm]
  · have h1 := lc i j hij
    have h2 := lc i (j+1) (by omega)
    have h3 := lc (i+1) j (by omega)
    have h4 := lc (i+1) (j+1) (by omega)
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem rankLC (n : Nat) : LC (rank n) := by
  induction n with
  | zero =>
    intro i j hij
    simp [rank]
  | succ n ih =>
    intro i j hij
    cases i with
    | zero => simp [rank]
    | succ a =>
      cases j with
      | zero => omega
      | succ b =>
        have hab : a≤b := by omega
        have h := sumLC ih a b hab
        have h' : (a+1)*(b+2) ≤ (a+2)*(b+1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        have fin := Nat.mul_le_mul h' h
        simpa only [rank, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using fin

theorem rank_zero_of_lt {n k : Nat} (h : n<k) : rank n k=0 := by
  induction n generalizing k with
  | zero => simp [rank, show k≠0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [rank, ih (k:=k) (by omega), ih (k:=k+1) (by omega)]

theorem rank_pos {n k : Nat} (h0 : 1≤k) (h1 : k≤n) : 0<rank n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ a =>
      change 0 < (a+1)*(rank n a + rank n (a+1))
      apply Nat.mul_pos (by omega)
      by_cases ha : 0<a
      · have := ih (k:=a) (by omega) (by omega); omega
      · have h : a=0 := by omega
        subst a
        cases n with
        | zero => decide
        | succ n =>
          have pos := ih (k:=1) (by omega) (by omega)
          change 0 < rank (n+1) 0 + rank (n+1) 1
          omega

theorem onceDown {n i j : Nat} (hp : 0<rank n i) (h : rank n (i+1) ≤ rank n i)
    (ij : i≤j) : rank n (j+1) ≤ rank n j := by
  have z := Nat.le_trans (rankLC n i j ij) (Nat.mul_le_mul_right (rank n j) h)
  exact Nat.le_of_mul_le_mul_left z hp

/-- Earliest nonincrease on a finite interval, without choosing any
    logarithmic/root approximations for the modal rank. -/
theorem firstStop (f : Nat → Nat) (n : Nat) (hn : 1≤n)
    (endStop : f (n+1) ≤ f n) :
    ∃ p, 1≤p ∧ p≤n ∧ f (p+1)≤f p ∧
      ∀ j, 1≤j → j<p → f j<f (j+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ q, 1≤q ∧ q<n ∧ f (q+1)≤f q
    · obtain ⟨q,q1,qn,stop⟩ := earlier
      obtain ⟨p,p1,pq,st,prev⟩ := ih q qn q1 stop
      exact ⟨p,p1,by omega,st,prev⟩
    · refine ⟨n,hn,by omega,endStop,?_⟩
      intro j h1 hj
      by_cases z : f j < f (j+1)
      · exact z
      · exact False.elim (earlier ⟨j,h1,by omega,by omega⟩)

theorem peak (n : Nat) (hn : 1≤n) :
    ∃ p, 1≤p ∧ p≤n ∧ ∀ j, 1≤j → j<n →
       (j<p ↔ rank n j < rank n (j+1)) := by
  obtain ⟨p,h1,h2,stop,prev⟩ := firstStop (rank n) n hn (by
    rw [rank_zero_of_lt (by omega : n<n+1)]; omega)
  refine ⟨p,h1,h2,?_⟩
  intro j hj hn'
  constructor
  · exact prev j hj
  · intro h
    by_cases lt : j<p
    · exact lt
    · have := onceDown (rank_pos h1 h2) stop (by omega : p≤j); omega

end OrderedRankProof
