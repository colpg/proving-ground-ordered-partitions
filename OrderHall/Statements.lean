import Std

namespace OrderHall

/-- A level-k ordered partition of the labelled set Fin n. Every block is used. -/
def Level (n k : Nat) := { f : Fin n → Fin k // ∀ y, ∃ x, f x = y }

structure Part (n : Nat) where
  blocks : Nat
  assignment : Level n blocks

/-- One may merge consecutive blocks, never reorder them. Surjectivity of g follows
from surjectivity of both assignments, even though it is not required separately. -/
def Refines (a b : Part n) : Prop :=
  ∃ g : Fin a.blocks → Fin b.blocks,
    (∀ i j, i ≤ j → g i ≤ g j) ∧ ∀ x, g (a.assignment.val x) = b.assignment.val x

def Inj {α β : Type} (f : α → β) := ∀ x y, f x = f y → x = y

/-- Any antichain injects into some level. Using labelled finite indices makes
cardinality comparison independent of a counting formula or a particular enumeration. -/
def SpernerAt (n : Nat) : Prop :=
  ∀ m (A : Fin m → Part n), (∀ i j, i ≠ j → ¬Refines (A i) (A j)) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ f : Fin m → Level n k, Inj f

def Step (n j : Nat) (f : Level n j) (g : Level n (j+1)) : Prop :=
  Refines ⟨j+1,g⟩ ⟨j,f⟩

def Up (n j : Nat) : Prop :=
  ∃ f : Level n j → Level n (j+1), Inj f ∧ ∀ x, Step n j x (f x)

def Down (n j : Nat) : Prop :=
  ∃ f : Level n (j+1) → Level n j, Inj f ∧ ∀ x, Step n j (f x) x

def Toward (n peak j : Nat) := if j < peak then Up n j else Down n j

/-- Rossi's integer weights. choose uses Pascal's recurrence, not division. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | s+1, i+1 => choose s i + choose s (i+1)
def w (s : Nat) : Nat := if s ≤ 2 then 11 else if s = 3 then 12 else 14
def mass (s : Nat) := (s-1) * w s
def scale := 1000000
def term (total a b : Nat) : Nat :=
  let den := choose (a+b) a * (total + mass (a+b) - mass a - mass b)
  (scale * w (a+b) + den - 1) / den
def edges (total : Nat) : List Nat → Nat
  | a::b::xs => term total a b + edges total (b::xs)
  | _ => 0
def load (b : List Nat) := edges ((b.map mass).sum) b
def BoundedLoad (n j : Nat) : Prop :=
  ∀ b : List Nat, b.length = j+1 → b.sum = n → (∀ x ∈ b, 0 < x) → load b ≤ scale

abbrev all_orders.Statement := ∀ n : Nat, 1 ≤ n → SpernerAt n
abbrev order_33.Statement := SpernerAt 33
abbrev critical_33.Statement := Up 33 23
abbrev other_ranks_33.Statement :=
  ∀ j, 1 ≤ j → j < 33 → j ≠ 23 → Toward 33 24 j
abbrev chain_principle.Statement :=
  ∀ n p, 1 ≤ p → p ≤ n → (∀ j, 1 ≤ j → j < n → Toward n p j) → SpernerAt n
abbrev load_33.Statement := BoundedLoad 33 23
abbrev fractional_bridge.Statement :=
  ∀ n j, 1 ≤ j → j < n → BoundedLoad n j → Up n j

/-- Finite part of the proposed matching construction. The peak may depend
on n but must work for every adjacent pair at that n. -/
abbrev finite_current_matchings.Statement : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≤ 198 →
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ ∀ j, 1 ≤ j → j < n → Toward n p j

/-- Infinite part: actual labelled, cover-respecting matchings for every
adjacent pair, with a common peak at each order. -/
abbrev uniform_current_matchings.Statement : Prop :=
  ∀ n : Nat, 199 ≤ n →
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ ∀ j, 1 ≤ j → j < n → Toward n p j

end OrderHall
