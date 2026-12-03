import OrderHall.Statements

namespace OrderHall.Load33Proof

private def mark (x : Nat) := if 1<x then 1 else 0
private def massSum (xs : List Nat) := (xs.map mass).sum
private def marks (xs : List Nat) := (xs.map mark).sum

private theorem massFacts (xs : List Nat) (positive : ∀ x∈xs, 0<x) :
    11*xs.sum ≤ massSum xs+11*xs.length ∧
    14*xs.sum ≤ massSum xs+14*xs.length+4*marks xs := by
  induction xs with
  | nil => simp [massSum,marks]
  | cons x xs ih =>
    have hx:=positive x (by simp)
    have prior:=ih (fun a h=>positive a (by simp [h]))
    have low : 11*x ≤ mass x+11 := by
      simp only [mass,w]; split <;> (try split) <;> omega
    have hi : 14*x ≤ mass x+14+4*mark x := by
      simp only [mass,w,mark]; split <;> split <;> (try split) <;> omega
    simp only [massSum,marks,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

private def den (t a b : Nat) := choose (a+b) a * (t+mass (a+b)-mass a-mass b)
private def Fits (t u d a b : Nat) := 0 < den t a b ∧
    scale*w (a+b) ≤ (u-d*(mark a+mark b))*den t a b ∧ d*(mark a+mark b)≤u
private instance (t u d a b : Nat) : Decidable (Fits t u d a b) := by unfold Fits; infer_instance
private def Table (t u d : Nat) := ∀ a b : Fin 10, a.val+b.val≤9 → Fits t u d (a.val+1) (b.val+1)
private instance (t u d : Nat) : Decidable (Table t u d) := by unfold Table; infer_instance

private theorem table1 : Table 99 50000 14000 := by decide +kernel
private theorem table2 : Table 102 48700 13800 := by decide +kernel
private theorem table3 : Table 106 47100 13200 := by decide +kernel
private theorem table4 : Table 110 45500 12800 := by decide +kernel
private theorem table5 : Table 118 43000 0 := by decide +kernel

private theorem score {t0 t u d a b} (tab : Table t0 u d) (ht : t0≤t)
    (ha : 0<a) (hb : 0<b) (hab : a+b≤11) :
    term t a b+d*(mark a+mark b)≤u := by
  let x : Fin 10 := ⟨a-1,by omega⟩
  let y : Fin 10 := ⟨b-1,by omega⟩
  have eqx : x.val+1=a := by dsimp [x]; omega
  have eqy : y.val+1=b := by dsimp [y]; omega
  have fit:=tab x y (by omega)
  rw [eqx,eqy] at fit
  obtain ⟨pos,numer,ok⟩:=fit
  have mono : den t0 a b ≤ den t a b := by
    unfold den
    apply Nat.mul_le_mul_left
    omega
  have numer':=Nat.le_trans numer (Nat.mul_le_mul_left (u-d*(mark a+mark b)) mono)
  have diff : (scale*w (a+b)+den t a b-1)/den t a b < u-d*(mark a+mark b)+1 := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm (den t a b),Nat.add_mul,Nat.one_mul]
    omega
  change (scale*w (a+b)+den t a b-1)/den t a b+d*(mark a+mark b)≤u
  omega

private theorem positive_length (xs : List Nat) (h : ∀ x∈xs,0<x) : xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have xp:=h x (by simp)
    have tt:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem edgesBound {t0 t u d} (tab : Table t0 u d) (ht : t0≤t)
    (a : Nat) (xs : List Nat) (pos : ∀ x∈a::xs, 0<x)
    (budget : (a::xs).sum ≤ (a::xs).length+9) :
    edges t (a::xs)+2*(d*marks (a::xs)) ≤ xs.length*u+d*mark a+d := by
  induction xs generalizing a with
  | nil =>
    have sm : mark a≤1 := by simp [mark]; split <;> omega
    have := Nat.mul_le_mul_left d sm
    simp [edges,marks] at *
    omega
  | cons b xs ih =>
    have pa:=pos a (by simp)
    have pb:=pos b (by simp)
    have restpos : ∀ x∈xs,0<x := fun x hx=>pos x (by simp [hx])
    have lenle:=positive_length xs restpos
    have pair : a+b≤11 := by simp at budget; omega
    have fact:=score tab ht pa pb pair
    have tailpos : ∀ v∈b::xs,0<v := fun v hv=>pos v (List.mem_cons_of_mem _ hv)
    have tail:=ih b tailpos (by simp at budget ⊢; omega)
    change term t a b+edges t (b::xs)+2*(d*(mark a+marks (b::xs)))≤(xs.length+1)*u+d*mark a+d
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at fact ⊢
    omega

theorem sufficient (b : List Nat) (l : b.length=24) (s : b.sum=33) (pos : ∀ x∈b,0<x) :
    load b ≤ 1000000 := by
  have facts:=massFacts b pos
  rw [l,s] at facts
  have useTable (t u d : Nat) (tt : Table t u d) (ht : t ≤ massSum b) :
      load b+2*(d*marks b) ≤ 23*u+2*d := by
    cases b with
    | nil => simp at l
    | cons a xs =>
      have len : xs.length=23 := by simp at l; omega
      have ed:=edgesBound tt ht a xs pos (by rw [l,s]; decide)
      rw [len] at ed
      have ma : mark a ≤ 1 := by unfold mark; split <;> decide
      have dh:=Nat.mul_le_mul_left d ma
      simp only [Nat.mul_one] at dh
      change edges (massSum (a::xs)) (a::xs)+2*(d*marks (a::xs)) ≤ 23*u+2*d
      omega
  by_cases t1 : massSum b < 102
  · have h:=useTable _ _ _ table1 (by omega); omega
  by_cases t2 : massSum b < 106
  · have h:=useTable _ _ _ table2 (by omega); omega
  by_cases t3 : massSum b < 110
  · have h:=useTable _ _ _ table3 (by omega); omega
  by_cases t4 : massSum b < 118
  · have h:=useTable _ _ _ table4 (by omega); omega
  have h:=useTable _ _ _ table5 (by omega)
  omega

end OrderHall.Load33Proof

theorem OrderHall.load_33 : OrderHall.load_33.Statement := by
  intro b len sm pos
  exact OrderHall.Load33Proof.sufficient b len sm pos

