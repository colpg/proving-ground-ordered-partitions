import OrderHall.Statements

-- BEGIN NEW STATEMENTS
/-- Finite witness campaign. Exact replay accounts for 19,503 comparisons:
19,379 exterior, 88 current estimates and 36 exceptional integer flows.
Proving this child requires labelled matchings, not a table of rank sizes. -/
abbrev OrderHall.finite_current_matchings.Statement : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≤ 198 →
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ ∀ j, 1 ≤ j → j < n → OrderHall.Toward n p j

/-- Infinite-range campaign. On cut masks of orbit mass n!/product(gap!),
a unit-birth, reciprocal-binomial-death current can be repaired on each
difficult rank. The proposed proof uses the four-gap enclosure, two
separating occupied dividers, and a contracting conservative exchange.
An asymptotic estimate for the width ratio does not establish this child. -/
abbrev OrderHall.uniform_current_matchings.Statement : Prop :=
  ∀ n : Nat, 199 ≤ n →
    ∃ p, 1 ≤ p ∧ p ≤ n ∧ ∀ j, 1 ≤ j → j < n → OrderHall.Toward n p j

-- BEGIN IMPLICATION
theorem OrderHall.indexed_currents_by_size
    (small : OrderHall.finite_current_matchings.Statement)
    (large : OrderHall.uniform_current_matchings.Statement)
    (chain : OrderHall.chain_principle.Statement) : OrderHall.all_orders.Statement := by
  intro n hn
  by_cases hs : n ≤ 198
  · obtain ⟨p, p1, pn, hp⟩ := small n hn hs
    exact chain n p p1 pn hp
  · obtain ⟨p, p1, pn, hp⟩ := large n (by omega)
    exact chain n p p1 pn hp
