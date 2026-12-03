import OrderHall.Statements

theorem OrderHall.order_33_by_ranks
    (h : OrderHall.critical_33.Statement) (others : OrderHall.other_ranks_33.Statement)
    (chains : OrderHall.chain_principle.Statement) : OrderHall.order_33.Statement := by
  apply chains 33 24 (by decide) (by decide)
  intro j lo hi
  by_cases eq : j = 23
  · subst j; exact h
  · exact others j lo hi eq
