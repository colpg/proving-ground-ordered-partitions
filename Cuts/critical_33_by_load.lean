import OrderHall.Statements

theorem OrderHall.critical_33_by_load
    (cert : OrderHall.load_33.Statement) (bridge : OrderHall.fractional_bridge.Statement) :
    OrderHall.critical_33.Statement := bridge 33 23 (by decide) (by decide) cert
