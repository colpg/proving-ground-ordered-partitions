import OrderHall.Statements

theorem OrderHall.indexed_currents_by_size
    (small : OrderHall.finite_current_matchings.Statement)
    (large : OrderHall.uniform_current_matchings.Statement)
    (chain : OrderHall.chain_principle.Statement) : OrderHall.all_orders.Statement := by
  intro n hn
  by_cases hs : n ≤ 198
  · obtain ⟨p, hp₁, hp₂, matchings⟩ := small n hn hs
    exact chain n p hp₁ hp₂ matchings
  · obtain ⟨p, hp₁, hp₂, matchings⟩ := large n (by omega)
    exact chain n p hp₁ hp₂ matchings
