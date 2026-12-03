import OrderHall.Statements

namespace OrderHall.ChainProof

private theorem identity (x : Part n) : Refines x x := ⟨id,fun _ _ e=>e,fun _=>rfl⟩
private theorem compose {a b c : Part n} (ab : Refines a b) (bc : Refines b c) : Refines a c := by
  obtain ⟨f,om,fe⟩:=ab
  obtain ⟨g,on,ge⟩:=bc
  exact ⟨g ∘ f,fun _ _ le=>on _ _ (om _ _ le),fun x=>by simp [Function.comp_apply,fe,ge]⟩

private structure Cover (n p l h : Nat) where
  label : (i : Nat) → l≤i → i≤h → Level n i → Level n p
  unique (i) (lo hi) : Inj (label i lo hi)
  linked (i j) (il ih jl jh) (x : Level n i) (y : Level n j) :
    i≤j → label i il ih x=label j jl jh y → Refines ⟨j,y⟩ ⟨i,x⟩

private theorem base (n p : Nat) : Nonempty (Cover n p p p) := by
  let label (i : Nat) (lo : p≤i) (hi : i≤p) (x : Level n i) : Level n p := (Nat.le_antisymm hi lo) ▸ x
  refine ⟨⟨label,?_,?_⟩⟩
  · intro i lo hi x y e
    have same : i=p := by omega
    subst i
    exact e
  · intro i j il ih jl jh x y ij e
    have a : i=p := by omega
    have b : j=p := by omega
    subst i; subst j
    change x=y at e
    subst y
    exact identity _

private theorem lower {n p l h} (bounds : l+1≤h) (prev : Nonempty (Cover n p (l+1) h))
    (step : Up n l) : Nonempty (Cover n p l h) := by
  obtain ⟨old⟩:=prev
  obtain ⟨up,inj,matchup⟩:=step
  let label (i : Nat) (lo : l≤i) (hi : i≤h) (x : Level n i) : Level n p :=
    if eq : i=l then old.label (l+1) (by omega) bounds (up (eq ▸ x))
      else old.label i (by omega) hi x
  refine ⟨⟨label,?_,?_⟩⟩
  · intro i lo hi x y e
    by_cases eq : i=l
    · subst i; simp only [label,dite_eq_left rfl] at e
      exact inj _ _ (old.unique _ _ _ _ _ e)
    · simp only [label,dite_eq_right eq] at e
      exact old.unique _ _ _ _ _ e
  · intro i j il ih jl jh x y ij e
    by_cases z : j=l
    · have zi : i=l := by omega
      subst i; subst j
      simp only [label,dite_eq_left rfl] at e
      have xy:=inj _ _ (old.unique _ _ _ _ _ e)
      subst y; exact identity _
    · by_cases a : i=l
      · subst i
        simp only [label,dite_eq_left rfl,dite_eq_right z] at e
        exact compose (old.linked _ _ _ _ _ _ _ _ (by omega) e) (matchup x)
      · simp only [label,dite_eq_right z,dite_eq_right a] at e
        exact old.linked _ _ _ _ _ _ _ _ ij e

private theorem higher {n p l h} (bounds : l≤h) (prev : Nonempty (Cover n p l h))
    (step : Down n h) : Nonempty (Cover n p l (h+1)) := by
  obtain ⟨old⟩:=prev
  obtain ⟨down,inj,matchdown⟩:=step
  let label (i : Nat) (lo : l≤i) (hi : i≤h+1) (x : Level n i) : Level n p :=
    if eq : i=h+1 then old.label h bounds (by omega) (down (eq ▸ x))
      else old.label i lo (by omega) x
  refine ⟨⟨label,?_,?_⟩⟩
  · intro i lo hi x y e
    by_cases eq : i=h+1
    · subst i; simp only [label,dite_eq_left rfl] at e
      exact inj _ _ (old.unique _ _ _ _ _ e)
    · simp only [label,dite_eq_right eq] at e
      exact old.unique _ _ _ _ _ e
  · intro i j il ih jl jh x y ij e
    by_cases z : i=h+1
    · have zz : j=h+1 := by omega
      subst i; subst j
      simp only [label,dite_eq_left rfl] at e
      have xy:=inj _ _ (old.unique _ _ _ _ _ e)
      subst y; exact identity _
    · by_cases a : j=h+1
      · subst j
        simp only [label,dite_eq_right z,dite_eq_left rfl] at e
        exact compose (matchdown y) (old.linked _ _ _ _ _ _ _ _ (by omega) e)
      · simp only [label,dite_eq_right z,dite_eq_right a] at e
        exact old.linked _ _ _ _ _ _ _ _ ij e

private theorem lowerTo {n p} (up : ∀ j, 1≤j → j<p → Up n j)
    (j : Nat) (hj : 1≤j) (le : j≤p) : Nonempty (Cover n p j p) := by
  by_cases eq : j=p
  · subst j; apply base
  · exact lower (by omega) (lowerTo up (j+1) (by omega) (by omega)) (up j hj (by omega))
termination_by p-j

private theorem higherTo {n p} (hp : 1≤p) (v : Nonempty (Cover n p 1 p))
    (down : ∀ j, p≤j → j<n → Down n j) (j : Nat) (lo : p≤j) (hi : j≤n) :
    Nonempty (Cover n p 1 j) := by
  by_cases eq : j=p
  · subst j; exact v
  · cases j with
    | zero => omega
    | succ k => exact higher (by omega) (higherTo hp v down k (by omega) (by omega)) (down k (by omega) (by omega))

private theorem bounds {n : Nat} (hn : 1≤n) (x : Part n) : 1≤x.blocks ∧ x.blocks≤n := by
  have zero : Fin n := ⟨0,by omega⟩
  have nonempty := (x.assignment.val zero).isLt
  let choose (j : Fin x.blocks) := Classical.choose (x.assignment.property j)
  have spec (j) : x.assignment.val (choose j)=j := Classical.choose_spec (x.assignment.property j)
  have nd : ((List.finRange x.blocks).map choose).Nodup := by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange _).imp ?_
    intro a b ne eq
    apply ne
    exact (spec a).symm.trans ((congrArg x.assignment.val eq).trans (spec b))
  have count:=nd.length_le_of_subset (l₂:=List.finRange n) (by intro j _; exact List.mem_finRange _)
  simp at count
  exact ⟨by omega,count⟩

end OrderHall.ChainProof

theorem OrderHall.chain_principle : OrderHall.chain_principle.Statement := by
  intro n p hp pn towards m A anti
  have up (j) (hj : 1≤j) (lo : j<p) : Up n j := by
    simpa [Toward,lo] using towards j hj (by omega)
  have down (j) (lo : p≤j) (hi : j<n) : Down n j := by
    have ne : ¬ j<p := by omega
    simpa [Toward,ne] using towards j (by omega) hi
  obtain ⟨cover⟩:=ChainProof.higherTo hp (ChainProof.lowerTo up 1 (by omega) hp) down n pn (by omega)
  have lim (i : Fin m) := ChainProof.bounds (by omega : 1≤n) (A i)
  let f (i : Fin m) := cover.label (A i).blocks (lim i).1 (lim i).2 (A i).assignment
  refine ⟨p,hp,pn,f,?_⟩
  intro i j e
  apply Classical.byContradiction
  intro ne
  by_cases le : (A i).blocks≤(A j).blocks
  · exact anti j i (Ne.symm ne) (cover.linked _ _ _ _ _ _ _ _ le e)
  · exact anti i j ne (cover.linked _ _ _ _ _ _ _ _ (by omega) e.symm)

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

namespace OrderHall.Hall

variable {α β : Type} {R : α → β → Prop}

def Covers (R : α → β → Prop) (B : List β) (S : List α) (T : List β) :=
  ∀ x∈S, ∀ y∈B, R x y → y∈T

def Condition (R : α → β → Prop) (A : List α) (B : List β) :=
  ∀ (S : List α) (T : List β), S.Nodup → S⊆A → T.Nodup → T⊆B → Covers R B S T → S.length≤T.length

structure Matching (R : α → β → Prop) (A : List α) (B : List β) where
  pick : (x : α) → x∈A → β
  mem (x h) : pick x h ∈ B
  allowed (x h) : R x (pick x h)
  unique (x y hx hy) : pick x hx=pick y hy → x=y

private noncomputable def minus (xs ys : List α) := by
  classical
  exact xs.filter (fun x=>decide (x∉ys))

private theorem inMinus {x : α} {a b : List α} : x∈minus a b ↔ x∈a ∧ x∉b := by classical simp [minus]
private theorem ndMinus {a b : List α} (nd : a.Nodup) : (minus a b).Nodup := by
  classical
  exact List.Pairwise.filter _ nd
private theorem appND {s t : List α} (ns : s.Nodup) (nt : t.Nodup)
    (disj : ∀ x∈t,x∉s) : (s++t).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨ns,nt,fun a ha b hb eq=>disj b hb (eq ▸ ha)⟩
private theorem lessMinus {a t : List α} (nd : a.Nodup) (ns : t.Nodup) (sub : t⊆a)
    (pos : 0<t.length) : (minus a t).length<a.length := by
  have u:=appND ns (ndMinus (b:=t) nd) (fun x m=>(inMinus.mp m).2)
  have le:=u.length_le_of_subset (l₂:=a) (by
    intro x hx; rcases List.mem_append.mp hx with h|h
    · exact sub h
    · exact (inMinus.mp h).1)
  simp at le
  omega

private theorem combine {a s : List α} {b t : List β} (sub : t⊆b)
    (first : Nonempty (Matching R s t)) (rest : Nonempty (Matching R (minus a s) (minus b t))) :
    Nonempty (Matching R a b) := by
  classical
  obtain ⟨l⟩:=first; obtain ⟨r⟩:=rest
  let f (x : α) (h : x∈a) := if e : x∈s then l.pick x e else r.pick x (inMinus.mpr ⟨h,e⟩)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro x hx; unfold f; split
    · exact sub (l.mem _ _)
    · exact (inMinus.mp (r.mem _ _)).1
  · intro x hx; unfold f; split
    · exact l.allowed _ _
    · exact r.allowed _ _
  · intro x y hx hy eq
    by_cases sx : x∈s <;> by_cases sy : y∈s <;> simp only [f,sx,sy,dite_true,dite_false] at eq
    · exact l.unique _ _ _ _ eq
    · exact False.elim ((inMinus.mp (r.mem _ _)).2 (eq ▸ l.mem x sx))
    · exact False.elim ((inMinus.mp (r.mem _ _)).2 (eq.symm ▸ l.mem y sy))
    · exact r.unique _ _ _ _ eq

theorem marriage (A : List α) (B : List β) (na : A.Nodup) (nb : B.Nodup)
    (hall : Condition R A B) : Nonempty (Matching R A B) := by
  classical
  cases A with
  | nil => exact ⟨⟨fun _ h=>False.elim (by simpa using h),by simp,by simp,by simp⟩⟩
  | cons a as =>
    let A:=a::as
    by_cases tight : ∃ S : List α, ∃ T : List β, S.Nodup ∧ S⊆A ∧ T.Nodup ∧ T⊆B ∧
        Covers R B S T ∧ 0<S.length ∧ S.length<A.length ∧ S.length=T.length
    · obtain ⟨s,t,ns,sa,nt,tb,cov,pos,small,exactly⟩:=tight
      have left : Condition R s t := by
        intro x y nx xs ny yt c
        apply hall x y nx (List.Subset.trans xs sa) ny (List.Subset.trans yt tb)
        intro v hv q hq edge
        exact c v hv q (cov v (xs hv) q hq edge) edge
      have right : Condition R (minus A s) (minus B t) := by
        intro x y nx xs ny yt c
        have xu : (s++x).Nodup := appND ns nx (fun _ h=>(inMinus.mp (xs h)).2)
        have yu : (t++y).Nodup := appND nt ny (fun _ h=>(inMinus.mp (yt h)).2)
        have res:=hall (s++x) (t++y) xu (by intro z hz; rcases List.mem_append.mp hz with h|h; exact sa h; exact (inMinus.mp (xs h)).1)
          yu (by intro z hz; rcases List.mem_append.mp hz with h|h; exact tb h; exact (inMinus.mp (yt h)).1) (by
            intro v hv q hq edge
            apply List.mem_append.mpr
            rcases List.mem_append.mp hv with h|h
            · exact Or.inl (cov v h q hq edge)
            · by_cases member : q∈t
              · exact Or.inl member
              · exact Or.inr (c v h q (inMinus.mpr ⟨hq,member⟩) edge))
        simp only [List.length_append] at res; omega
      have restSmall := lessMinus na ns sa pos
      exact combine tb (marriage s t ns nt left) (marriage _ _ (ndMinus na) (ndMinus nb) right)
    · have aA : a∈A := by simp [A]
      have edge : ∃ b∈B, R a b := by
        apply Classical.byContradiction; intro no
        have le:=hall [a] [] (by simp) (by simpa using aA) (by simp) (by simp) (by
          intro v hv y hy h; simp at hv; subst v; exact False.elim (no ⟨y,hy,h⟩))
        simp at le
      obtain ⟨b,bb,ab⟩:=edge
      have right : Condition R (minus A [a]) (minus B [b]) := by
        intro x y nx xs ny yt c
        by_cases empty : x=[]
        · simp [empty]
        have xA : x⊆A := fun _ h=>(inMinus.mp (xs h)).1
        have xsmall : x.length<A.length := Nat.lt_of_le_of_lt (nx.length_le_of_subset xs) (lessMinus na (by simp : [a].Nodup) (by simpa using aA) (by simp))
        have ny' : (b::y).Nodup := List.nodup_cons.mpr ⟨by
          intro hit; have := (inMinus.mp (yt hit)).2; simp at this,ny⟩
        have sub' : b::y ⊆ B := by
          intro q m; rcases List.mem_cons.mp m with rfl|m
          · exact bb
          · exact (inMinus.mp (yt m)).1
        have cov : Covers R B x (b::y) := by
          intro v hv q hq h
          by_cases eq : q=b
          · simp [eq]
          · exact List.mem_cons_of_mem b (c v hv q (inMinus.mpr ⟨hq,by simpa using eq⟩) h)
        have le:=hall x (b::y) nx xA ny' sub' cov
        have ne : x.length ≠ (b::y).length := fun eq=>tight ⟨x,b::y,nx,xA,ny',sub',cov,List.length_pos_iff.mpr empty,xsmall,eq⟩
        simp only [List.length_cons] at *; omega
      have one : Nonempty (Matching R [a] [b]) := by
        refine ⟨⟨fun _ _=>b,by simp,?_,?_⟩⟩
        · intro x m; simp at m; subst x; exact ab
        · intro x y hx hy _; simp at hx hy; exact hx.trans hy.symm
      have sa : [a]⊆A := by simpa using aA
      have small := lessMinus na (by simp : [a].Nodup) sa (by simp)
      exact combine (by simpa using bb) one (marriage _ _ (ndMinus na) (ndMinus nb) right)
termination_by A.length
decreasing_by all_goals first | assumption | simp_all [A]

end OrderHall.Hall

namespace OrderHall.Hall

def total (xs : List α) (f : α → Nat) := (xs.map f).sum
theorem cons_total (x : α) (xs : List α) (f : α → Nat) : total (x::xs) f = f x+total xs f := rfl

theorem transport {xs ys : List α} (e : xs.Perm ys) (f : α → Nat) : total xs f=total ys f := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [cons_total,ih]
  | swap => simp only [cons_total,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem restrict {xs ys : List α} (nd : xs.Nodup) (f : α → Nat)
    (sub : ∀ x∈xs, 0<f x → x∈ys) : total xs f ≤ total ys f := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨fresh,nn⟩:=List.nodup_cons.mp nd
    by_cases zero : f a=0
    · have tail:=ih nn (ys:=ys) (fun x hx=>sub x (by simp [hx]))
      simpa [cons_total,zero] using tail
    · have ay:=sub a (by simp) (by omega)
      have tail:=ih nn (ys:=ys.erase a) (by
        intro x hx hp
        apply (List.mem_erase_of_ne (show x≠a by intro e; exact fresh (e ▸ hx))).mpr
        exact sub x (by simp [hx]) hp)
      rw [transport (List.perm_cons_erase ay) f,cons_total,cons_total]
      omega

theorem add_total (xs : List α) (f g : α → Nat) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cons_total,ih]; omega

theorem zero_total (xs : List α) : total xs (fun _=>0)=0 := by
  induction xs with | nil => rfl | cons x xs ih => simp [cons_total,ih]

theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => exact (zero_total ys).symm
  | cons x xs ih => simp only [cons_total,add_total,ih]

theorem bounded (xs : List α) (f : α → Nat) (C : Nat) (le : ∀ x∈xs, f x≤C) :
    total xs f ≤ xs.length*C := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have t:=ih (fun y hy=>le y (by simp [hy]))
    have b:=le x (by simp)
    simp only [cons_total,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem enough (xs : List α) (f : α → Nat) (C : Nat) (le : ∀ x∈xs, C≤f x) :
    xs.length*C ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have t:=ih (fun y hy=>le y (by simp [hy]))
    have b:=le x (by simp)
    simp only [cons_total,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem total_congr (xs : List α) {f g : α → Nat} (eq : ∀ x∈xs, f x=g x) : total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons_total,cons_total,eq x (by simp),ih (fun y hy=>eq y (by simp [hy]))]

theorem weighted {α β : Type} {R : α → β → Prop} {A : List α} {B : List β} (na : A.Nodup) (nb : B.Nodup)
    (f : α → β → Nat) (C : Nat) (pos : 0<C)
    (source : ∀ x∈A,C≤total B (f x)) (sink : ∀ y∈B,total A (fun x=>f x y)≤C)
    (edge : ∀ x∈A, ∀ y∈B, 0<f x y → R x y) : Nonempty (Matching R A B) := by
  apply marriage A B na nb
  intro S T ns sa nt tb cover
  have row (x) (m : x∈S) : C≤total T (f x) := Nat.le_trans (source _ (sa m))
    (restrict nb _ (fun y hy hp=>cover x m y hy (edge x (sa m) y hy hp)))
  have col (y) (m : y∈T) : total S (fun x=>f x y)≤C := Nat.le_trans
    (restrict ns _ (fun _ hx _=>sa hx)) (sink y (tb m))
  have low:=enough S (fun x=>total T (f x)) C row
  rw [swap S T f] at low
  have high:=bounded T _ C col
  apply Nat.le_of_not_gt
  intro gt
  have strict:=Nat.mul_lt_mul_of_pos_right gt pos
  omega
end OrderHall.Hall

namespace OrderHall.Listing
private def Listed (α : Type) := ∃ l : List α, ∀ x, x∈l
private theorem finfun {β : Type} (ls : Listed β) (n : Nat) : Listed (Fin n → β) := by
  obtain ⟨values,all⟩:=ls
  induction n with
  | zero =>
    let f : Fin 0 → β := fun x=>Fin.elim0 x
    refine ⟨[f],?_⟩
    intro g; have eq : g=f := funext (fun x=>Fin.elim0 x)
    simp [eq]
  | succ n ih =>
    obtain ⟨tails,complete⟩:=ih
    let cons (v : β) (f : Fin n → β) : Fin (n+1) → β := Fin.cases v f
    refine ⟨values.flatMap (fun v=>tails.map (cons v)),?_⟩
    intro f
    apply List.mem_flatMap.mpr
    refine ⟨f 0,all _,List.mem_map.mpr ⟨fun i=>f i.succ,complete _,?_⟩⟩
    funext x
    exact Fin.cases rfl (fun _=>rfl) x

private theorem subtype {α : Type} (p : α → Prop) (ls : Listed α) : Listed {x // p x} := by
  classical
  obtain ⟨all,full⟩:=ls
  let filtered:=all.filter (fun x=>decide (p x))
  let lift (x : {x//x∈filtered}) : {x//p x} := ⟨x.val, of_decide_eq_true (List.mem_filter.mp x.property).2⟩
  refine ⟨filtered.attach.map lift,?_⟩
  intro x
  have mem : x.val∈filtered := List.mem_filter.mpr ⟨full _,decide_eq_true x.property⟩
  exact List.mem_map.mpr ⟨⟨x.val,mem⟩,List.mem_attach _ _,Subtype.ext rfl⟩

private theorem dedup (xs : List α) : ∃ ys : List α, ys.Nodup ∧ ∀ x, x∈ys ↔ x∈xs := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,eq⟩:=ih
    by_cases mem : x∈ys
    · refine ⟨ys,nd,?_⟩
      intro z
      simp only [List.mem_cons];constructor
      · exact fun h=>Or.inr ((eq z).mp h)
      · rintro (rfl | h); exact mem; exact (eq z).mpr h
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨mem,nd⟩,fun z=>by simp only [List.mem_cons,eq]⟩

theorem levels (n j : Nat) : ∃ A : List (Level n j), A.Nodup ∧ ∀ x,x∈A := by
  have src:=finfun (β:=Fin j) ⟨List.finRange j,fun _=>List.mem_finRange _⟩ n
  obtain ⟨all,full⟩:=subtype (fun f : Fin n → Fin j=>∀ y,∃ x,f x=y) src
  obtain ⟨a,nd,eq⟩:=dedup all
  exact ⟨a,nd,fun x=>(eq x).mpr (full x)⟩

end OrderHall.Listing

namespace OrderHall.Flow
open Hall

def collapse {j} (r : Fin j) (z : Fin (j+1)) : Fin j :=
  if h : z.val≤r.val then ⟨z.val,by omega⟩ else ⟨z.val-1,by omega⟩

private theorem onto {j} (r y : Fin j) : ∃ z, collapse r z=y := by
  by_cases small : y.val≤r.val
  · exact ⟨⟨y.val,by omega⟩,by apply Fin.ext; simp [collapse,small]⟩
  · let z : Fin (j+1) := ⟨y.val+1,by omega⟩
    refine ⟨z,?_⟩
    apply Fin.ext
    have ne : ¬ z.val≤r.val := by dsimp [z]; omega
    simp [collapse,ne,z]

def merge {n j} (g : Level n (j+1)) (r : Fin j) : Level n j := by
  refine ⟨fun x=>collapse r (g.val x),?_⟩
  intro y
  obtain ⟨z,eq⟩:=onto r y
  obtain ⟨x,h⟩:=g.property z
  exact ⟨x,by simp [h,eq]⟩

theorem merge_step {n j} (g : Level n (j+1)) (r : Fin j) : Step n j (merge g r) g := by
  refine ⟨collapse r,?_,fun _=>rfl⟩
  intro i k le
  change i.val≤k.val at le
  change (collapse r i).val ≤ (collapse r k).val
  unfold collapse; split <;> split <;> simp only <;> omega

def size {n j} (g : Level n j) (b : Fin j) := total (List.finRange n) (fun x=>if g.val x=b then 1 else 0)
def profile {n j} (g : Level n j) := List.ofFn (size g)

theorem size_pos {n j} (g : Level n j) (b : Fin j) : 0<size g b := by
  obtain ⟨x,eq⟩:=g.property b
  have h:=restrict (by simp : [x].Nodup) (ys:=List.finRange n) (fun v=>if g.val v=b then 1 else 0)
    (fun v _ _=>List.mem_finRange v)
  simp [total,eq] at h
  unfold size total
  omega

theorem delta {α} [DecidableEq α] (xs : List α) (q : α) (v : Nat) (nd : xs.Nodup) (hit : q∈xs) :
    total xs (fun x=>if x=q then v else 0)=v := by
  have pr:=transport (List.perm_cons_erase hit) (fun x=>if x=q then v else 0)
  have no : q∉xs.erase q := by
    have tmp:=(List.perm_cons_erase hit).nodup nd
    exact (List.nodup_cons.mp tmp).1
  rw [pr,cons_total,ite_eq_left rfl,total_congr _ (g:=fun _=>0) (by intro x hx; have ne : x≠q := fun e=>no (e ▸ hx); simp [ne]),zero_total,Nat.add_zero]

theorem profile_sum {n j} (g : Level n j) : (profile g).sum=n := by
  have same : (profile g).sum=total (List.finRange j) (fun b=>total (List.finRange n) (fun x=>if g.val x=b then 1 else 0)) := by
    change (List.ofFn (size g)).sum=((List.finRange j).map (size g)).sum
    simp [List.finRange,List.map_ofFn,Function.comp_def]
  rw [same,swap]
  have fixed (x : Fin n) : total (List.finRange j) (fun b=>if g.val x=b then 1 else 0)=1 := by
    simp only [eq_comm (a:=g.val x)]
    exact delta _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
  rw [total_congr _ (g:=fun _=>1) (fun x _=>fixed x)]
  simp [total,List.map_const',List.sum_replicate_nat]

private theorem sequence {j} (f : Fin (j+1)→Nat) (t : Nat) :
    edges t (List.ofFn f)=total (List.finRange j) (fun r=>term t (f r.castSucc) (f r.succ)) := by
  induction j with
  | zero => simp [List.ofFn_succ,edges,total]
  | succ j ih =>
    rw [List.ofFn_succ]
    have eq:=ih (fun i=>f i.succ)
    rw [List.ofFn_succ] at eq
    rw [List.ofFn_succ (f:=fun i=>f i.succ),List.finRange_succ,cons_total]
    change term t (f 0) (f 1)+edges t _ = term t _ _+_
    rw [eq]
    simp [total,List.map_map,Function.comp_def]

def weight {n j} (b : Level n (j+1)) (r : Fin j) :=
  term (((profile b).map mass).sum) (size b r.castSucc) (size b r.succ)

noncomputable def ticket {n j} (a : Level n j) (b : Level n (j+1)) : Nat := by
  classical
  exact total (List.finRange j) (fun r=>if a=merge b r then weight b r else 0)

theorem incoming {n j} (b : Level n (j+1)) (A : List (Level n j)) (nd : A.Nodup) (full : ∀ a,a∈A) :
    total A (fun a=>ticket a b)=load (profile b) := by
  classical
  unfold ticket
  rw [swap]
  unfold load profile
  rw [sequence]
  apply total_congr
  intro r _
  exact delta A (merge b r) (weight b r) nd (full _)

theorem supported {n j} (a : Level n j) (b : Level n (j+1)) (pos : 0<ticket a b) : Step n j a b := by
  classical
  apply Classical.byContradiction
  intro no
  have eq : ticket a b=0 := by
    unfold ticket
    rw [total_congr _ (g:=fun _=>0) (by
      intro r _
      have ne : a ≠ merge b r := fun e=>no (e ▸ merge_step b r)
      simp [ne]),zero_total]
  omega

def ParentsReceive := ∀ n j, 1≤j → j<n → ∀ (a : Level n j) (B : List (Level n (j+1))),
  B.Nodup → (∀ b,b∈B) → scale ≤ total B (ticket a)

theorem bridge_of_counts (rows : ParentsReceive) : fractional_bridge.Statement := by
  intro n j hj lo bound
  obtain ⟨A,na,allA⟩:=Listing.levels n j
  obtain ⟨B,nb,allB⟩:=Listing.levels n (j+1)
  have col (b) (_ : b∈B) : total A (fun a=>ticket a b)≤scale := by
    rw [incoming b A na allA]
    apply bound
    · simp [profile]
    · apply profile_sum
    · intro x hx; obtain ⟨r,rfl⟩:=List.mem_ofFn.mp hx; apply size_pos
  obtain ⟨m⟩:=weighted (R:=Step n j) na nb ticket scale (by decide) (fun a _=>rows n j hj lo a B nb allB) col (fun a _ b _=>supported a b)
  exact ⟨fun a=>m.pick a (allA a),fun x y e=>m.unique x y _ _ e,fun x=>m.allowed x _⟩

end OrderHall.Flow

namespace OrderHall.SplitCount
open Flow Hall

def fiber {n j} (a : Level n j) (r : Fin j) := (List.finRange n).filter (fun x=>decide (a.val x=r))

theorem tally {α} (xs : List α) (f : α → Bool) :
    total xs (fun x=>if f x then 1 else 0)=(xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases e : f a <;> simp [cons_total,e,ih,Nat.add_comm]

theorem fiber_size {n j} (a : Level n j) (r : Fin j) : size a r=(fiber a r).length := by
  simpa [size,fiber] using tally (List.finRange n) (fun x=>decide (a.val x=r))

theorem mem_fiber {n j} {a : Level n j} {r x} : x∈fiber a r ↔ a.val x=r := by simp [fiber,List.mem_finRange]

def picks {α} : List α → Nat → List (List α)
  | _,0 => [[]]
  | [],_+1 => []
  | a::as,k+1 => (picks as k).map (a::·) ++ picks as (k+1)

theorem picks_count (l : List α) (k : Nat) : (picks l k).length=choose l.length k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => simp [picks,choose,ih]

theorem picks_spec (l : List α) (k : Nat) (u : List α) (h : u∈picks l k) : u.length=k ∧ u.Sublist l := by
  induction l generalizing k u with
  | nil => cases k with
           | zero => simp [picks] at h; subst u; simp
           | succ k => simp [picks] at h
  | cons a as ih =>
    cases k with
    | zero => simp [picks] at h; subst u; simp
    | succ k =>
      simp only [picks,List.mem_append,List.mem_map] at h
      rcases h with ⟨t,mt,rfl⟩|m
      · obtain ⟨len,sub⟩:=ih k t mt
        exact ⟨by simp [len],sub.cons_cons a⟩
      · obtain ⟨len,sub⟩:=ih (k+1) u m
        exact ⟨len,sub.cons a⟩

theorem picks_nodup (l : List α) (nd : l.Nodup) (k : Nat) : (picks l k).Nodup := by
  induction l generalizing k with
  | nil => cases k <;> simp [picks]
  | cons a as ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    cases k with
    | zero => simp [picks]
    | succ k =>
      apply List.nodup_append.mpr
      refine ⟨List.pairwise_map.mpr ((ih rest k).imp (fun ne eq=>ne (List.cons.inj eq).2)),ih rest _,?_⟩
      intro u hu v hv eq
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hu
      subst v
      exact fresh ((picks_spec as _ _ hv).2.subset (by simp))

theorem canonical [DecidableEq α] {l t : List α} (sub : t.Sublist l) (nd : l.Nodup) :
    l.filter (fun a=>decide (a∈t))=t := by
  induction sub with
  | slnil => rfl
  | @cons t l x s ih =>
    have rn:=List.nodup_cons.mp nd
    have ne : x∉t := fun m=>rn.1 (s.subset m)
    simpa [ne] using ih rn.2
  | @cons_cons t l x s ih =>
    have rn:=List.nodup_cons.mp nd
    have eq : l.filter (fun a=>decide (a∈x::t))=l.filter (fun a=>decide (a∈t)) := by
      apply List.filter_congr
      intro a ha
      have ne : a≠x := fun eq=>rn.1 (eq ▸ ha)
      simp [ne]
    rw [List.filter_cons_of_pos (by simp),eq,ih rn.2]

end OrderHall.SplitCount

namespace OrderHall.SplitCount
open Flow Hall

theorem collapse_cases {j} (r : Fin j) (s t : Fin (j+1)) (e : collapse r s=collapse r t) :
    s=t ∨ (s=r.castSucc ∧ t=r.succ) ∨ (s=r.succ ∧ t=r.castSucc) := by
  have ev:=congrArg Fin.val e
  simp only [collapse] at ev
  simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  split at ev <;> split at ev <;> simp only at ev <;> omega

def place {n j} (a : Level n j) (r : Fin j) (u : List (Fin n)) (x : Fin n) : Fin (j+1) :=
  if a.val x=r then (if x∈u then r.castSucc else r.succ)
  else if (a.val x).val<r.val then (a.val x).castSucc else (a.val x).succ

theorem collapses {n j} (a : Level n j) (r : Fin j) (u) (x) :
    collapse r (place a r u x)=a.val x := by
  apply Fin.ext
  unfold place collapse
  by_cases eq : a.val x=r
  · by_cases mem : x∈u <;> simp [eq,mem,Fin.val_succ,show ¬r.val+1≤r.val by omega]
  · have ne:=Fin.val_ne_of_ne eq
    by_cases lt : (a.val x).val<r.val
    · simp [eq,lt, Nat.le_of_lt lt]
    · have greater : ¬(a.val x).val+1≤r.val := by omega
      simp [eq,lt,greater]

theorem left_iff {n j} (a : Level n j) (r : Fin j) (u) (x) :
    place a r u x=r.castSucc ↔ a.val x=r ∧ x∈u := by
  by_cases eq : a.val x=r
  · by_cases h : x∈u <;> simp [place,eq,h,Fin.ext_iff]
  · have ne:=Fin.val_ne_of_ne eq
    by_cases lt : (a.val x).val<r.val <;> simp [place,eq,lt,Fin.ext_iff] <;> omega

theorem right_iff {n j} (a : Level n j) (r : Fin j) (u) (x) :
    place a r u x=r.succ ↔ a.val x=r ∧ x∉u := by
  by_cases eq : a.val x=r
  · by_cases h : x∈u <;> simp [place,eq,h,Fin.ext_iff]
  · have ne:=Fin.val_ne_of_ne eq
    by_cases lt : (a.val x).val<r.val <;> simp [place,eq,lt,Fin.ext_iff] <;> omega

def splitPart {n j} (a : Level n j) (r : Fin j) (u : List (Fin n)) (sub : u⊆fiber a r)
    (positive : 0<u.length) (small : u.length<(fiber a r).length) : Level n (j+1) := by
  refine ⟨place a r u,?_⟩
  intro z
  by_cases left : z=r.castSucc
  · obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil u (List.ne_nil_of_length_pos positive)
    exact ⟨x,((left_iff a r u x).mpr ⟨mem_fiber.mp (sub hx),hx⟩).trans left.symm⟩
  by_cases rt : z=r.succ
  · have free : ∃ x∈fiber a r, x∉u := by
      apply Classical.byContradiction; intro no
      have nd : (fiber a r).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
      have bound:=nd.length_le_of_subset (l₂:=u) (by intro x hx; apply Classical.byContradiction; intro m; exact no ⟨x,hx,m⟩)
      omega
    obtain ⟨x,hx,h⟩:=free
    exact ⟨x,((right_iff _ _ _ _).mpr ⟨mem_fiber.mp hx,h⟩).trans rt.symm⟩
  obtain ⟨x,hx⟩:=a.property (collapse r z)
  obtain same|⟨_,no⟩|⟨_,no⟩:=collapse_cases r (place a r u x) z ((collapses a r u x).trans hx)
  · exact ⟨x,same⟩
  · exact False.elim (rt no)
  · exact False.elim (left no)

theorem split_merge {n j} (a : Level n j) (r : Fin j) (u) (sub) (pos) (lt) :
    merge (splitPart a r u sub pos lt) r=a := by
  apply Subtype.ext; funext x; exact collapses a r u x

theorem split_left {n j} (a : Level n j) (r : Fin j) (u) (sub) (pos) (lt) (can : (fiber a r).filter (fun x=>decide (x∈u))=u) :
    fiber (splitPart a r u sub pos lt) r.castSucc=u := by
  refine Eq.trans ?_ can
  unfold fiber
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  change decide (place a r u x=r.castSucc) = _
  by_cases eq : a.val x=r <;> by_cases hit : x∈u <;> simp [left_iff,eq,hit]

end OrderHall.SplitCount

namespace OrderHall.SplitCount
open Flow Hall

def embed {j} (r q : Fin j) : Fin (j+1) := if q.val≤r.val then q.castSucc else q.succ
theorem embed_not {j} (r q : Fin j) : embed r q≠r.succ := by
  unfold embed; split <;> simp [Fin.ext_iff] <;> omega
theorem collapse_embed {j} (r q : Fin j) : collapse r (embed r q)=q := by
  apply Fin.ext
  unfold embed
  split
  next h => simp [collapse,h]
  next h => simp [collapse, show ¬q.val+1≤r.val by omega]
theorem embed_self {j} (r : Fin j) : embed r r=r.castSucc := by simp [embed]
private theorem embed_complete {j} (r : Fin j) (z : Fin (j+1)) (ne : z≠r.succ) :
    embed r (collapse r z)=z := by
  obtain h|⟨_,q⟩|⟨q,_⟩:=collapse_cases r _ z (collapse_embed r (collapse r z))
  · exact h
  · exact False.elim (ne q)
  · exact False.elim (embed_not _ _ q)

private theorem sum_embed {j} (r : Fin j) (f : Fin (j+1)→Nat) :
    total (List.finRange (j+1)) f = f r.succ+total (List.finRange j) (fun q=>f (embed r q)) := by
  have nd : ((List.finRange j).map (embed r)).Nodup := by
    apply List.pairwise_map.mpr
    refine (List.nodup_finRange _).imp ?_
    intro a b ne eq
    exact ne ((collapse_embed r a).symm.trans ((congrArg (collapse r) eq).trans (collapse_embed r b)))
  have first : r.succ∉(List.finRange j).map (embed r) := by
    intro h; obtain ⟨x,_,h⟩:=List.mem_map.mp h; exact embed_not _ _ h
  have perm := (List.perm_ext_iff_of_nodup (List.nodup_finRange (j+1)) (List.nodup_cons.mpr ⟨first,nd⟩)).mpr (by
    intro z
    simp only [List.mem_finRange,List.mem_cons,List.mem_map,true_iff]
    by_cases eq : z=r.succ
    · exact Or.inl eq
    · exact Or.inr ⟨collapse r z,True.intro,embed_complete r z eq⟩)
  simpa [total,List.map_map,Function.comp_def] using transport perm f

theorem merged_pair {n j} (b : Level n (j+1)) (r : Fin j) :
    size (merge b r) r = size b r.castSucc+size b r.succ := by
  unfold size
  rw [←add_total]
  apply total_congr
  intro x _
  change (if collapse r (b.val x)=r then _ else _) = _
  by_cases h : collapse r (b.val x)=r
  · have other := collapse_cases r (b.val x) (embed r r) (h.trans (collapse_embed r r).symm)
    rw [embed_self] at other
    rw [ite_eq_left h]
    rcases other with le|⟨le,_⟩|⟨ri,_⟩
    · simp [le,Fin.ext_iff]
    · simp [le,Fin.ext_iff]
    · simp [ri,Fin.ext_iff]
  · have left : b.val x≠r.castSucc := by
      intro eq; apply h; rw [eq,←embed_self]; apply collapse_embed
    have right : b.val x≠r.succ := by
      intro eq; apply h; rw [eq]; apply Fin.ext; simp [collapse,show ¬r.val+1≤r.val by omega]
    simp [h,left,right]
theorem merged_else {n j} (b : Level n (j+1)) (r q : Fin j) (ne : q≠r) :
    size (merge b r) q=size b (embed r q) := by
  unfold size
  apply total_congr
  intro x _
  change (if collapse r (b.val x)=q then _ else _) = _
  by_cases eq : collapse r (b.val x)=q
  · have z : b.val x ≠ r.succ := by
      intro e; rw [e] at eq
      have right : collapse r r.succ=r := by apply Fin.ext; simp [collapse,show ¬r.val+1≤r.val by omega]
      exact ne (eq.symm.trans right)
    have matchx:=embed_complete r (b.val x) z
    rw [eq] at matchx
    simp [eq,matchx]
  · have no : b.val x≠embed r q := fun e=>eq ((congrArg (collapse r) e).trans (collapse_embed _ _))
    simp [eq,no]

def parentMass {n j} (a : Level n j) := ((profile a).map mass).sum
theorem mass_exp {n j} (a : Level n j) : parentMass a = total (List.finRange j) (fun q=>mass (size a q)) := by
  simp [parentMass,profile,total,List.finRange,List.map_ofFn,Function.comp_def]
theorem mass_balance {n j} (b : Level n (j+1)) (r : Fin j) :
    parentMass b+mass (size (merge b r) r)=parentMass (merge b r)+mass (size b r.castSucc)+mass (size b r.succ) := by
  let a:=merge b r
  let l:=mass (size b r.castSucc)
  let p:=mass (size a r)
  have termwise (q : Fin j) : mass (size b (embed r q))+(if q=r then p else 0)=mass (size a q)+(if q=r then l else 0) := by
    by_cases eq : q=r
    · subst q; simp [p,l,Nat.add_comm,embed_self]
    · simp [eq,a,merged_else b r q eq]
  have proof:=total_congr (List.finRange j) (fun q _=>termwise q)
  simp only [add_total] at proof
  have spike (v : Nat) : total (List.finRange j) (fun q=>if q=r then v else 0)=v := by
    have per:=List.perm_cons_erase (List.mem_finRange r)
    have nd:=List.nodup_cons.mp (per.nodup (List.nodup_finRange _))
    rw [transport per,cons_total,ite_eq_left rfl,total_congr _ (g:=fun _=>0) (by intro x hx; have h : x≠r := fun e=>nd.1 (e ▸ hx); simp [h]),zero_total,Nat.add_zero]
  rw [spike,spike] at proof
  rw [mass_exp,mass_exp,sum_embed r]
  dsimp [a,p,l] at proof
  omega

end OrderHall.SplitCount

namespace OrderHall.SplitCount
open Flow Hall

private theorem massLower (xs : List Nat) : xs.sum≤xs.length+(xs.map mass).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : x≤1+mass x := by simp only [mass,w]; split <;> (try split) <;> omega
    simp only [List.sum_cons,List.length_cons,List.map_cons]
    omega

private theorem positiveMass {n j} (a : Level n j) (lt : j<n) : 0<parentMass a := by
  have low:=massLower (profile a)
  rw [profile_sum] at low
  have len : (profile a).length=j := by simp [profile]
  unfold parentMass
  omega

private theorem choose_pos (s i : Nat) (le : i≤s) : 0<choose s i := by
  induction s generalizing i with
  | zero =>
    have z : i=0 := by omega
    subst i
    decide
  | succ s ih =>
    cases i with
    | zero => exact Nat.zero_lt_one
    | succ i => have h:=ih i (by omega); simp only [choose]; omega

private def rounded (s i m : Nat) :=
  let den:=choose s i*m
  (scale*w s+den-1)/den

private theorem rounding (s i m : Nat) (hi : i≤s) (hm : 0<m) :
    scale*w s≤m*(choose s i*rounded s i m) := by
  let d:=choose s i*m
  have dp : 0<d := Nat.mul_pos (choose_pos _ _ hi) hm
  let num:=scale*w s
  have dec:=Nat.mod_add_div (num+d-1) d
  have frac:=Nat.mod_lt (num+d-1) dp
  have v : num ≤ d*((num+d-1)/d) := by omega
  change num≤m*(choose s i*((num+d-1)/d))
  rw [←Nat.mul_assoc,Nat.mul_comm m];exact v

private noncomputable def piece {n j} (a : Level n j) (b : Level n (j+1)) (r : Fin j) : Nat := by
  classical
  exact if a=merge b r then weight b r else 0

private noncomputable def band {n j} (a : Level n j) (r : Fin j) (i : Nat) (b : Level n (j+1)) :=
  if i=size b r.castSucc then piece a b r else 0

private theorem same_rate {n j} (a : Level n j) (b : Level n (j+1)) (r : Fin j) (i : Nat)
    (same : merge b r=a) (sz : size b r.castSucc=i) :
    band a r i b=rounded (size a r) i (parentMass a) := by
  classical
  have sizeEq:=merged_pair b r
  have massEq:=mass_balance b r
  rw [same,sz] at sizeEq massEq
  have reduce : parentMass b+mass (i+size b r.succ)-mass i-mass (size b r.succ)=parentMass a := by
    rw [←sizeEq]; omega
  simp only [band,piece,sz,same,ite_true,ite_eq_left rfl]
  change term (parentMass b) (size b r.castSucc) (size b r.succ)=_
  unfold term rounded
  rw [sz,reduce,←sizeEq]

private theorem contribution {n j} (a : Level n j) (r : Fin j) (B : List (Level n (j+1)))
    (full : ∀ b,b∈B) (i : Nat) (nonzero : 0<i) (less : i<size a r) (hn : j<n) :
    scale*w (size a r)≤parentMass a*total B (band a r i) := by
  classical
  let l:=fiber a r
  let choices:=picks l i
  have nd : l.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have ndc : choices.Nodup:=picks_nodup l nd i
  have props (z : {u//u∈choices}) := picks_spec l i z.val z.property
  have bound : i<l.length := by simpa [l,←fiber_size] using less
  let child (z : {u//u∈choices}) := splitPart a r z.val (props z).2.subset (by rw [(props z).1]; exact nonzero) (by rw [(props z).1]; exact bound)
  have recovers (z : {u//u∈choices}) : fiber (child z) r.castSucc=z.val := split_left _ _ _ _ _ _
    (canonical (props z).2 nd)
  let children:=choices.attach.map child
  have ns : (choices.attach.map Subtype.val).Nodup := by simpa using ndc
  have nc : children.Nodup := by
    apply List.pairwise_map.mpr
    refine (List.pairwise_map.mp ns).imp ?_
    intro z bz neq eq
    exact neq ((recovers z).symm.trans ((congrArg (fun t=>fiber t r.castSucc) eq).trans (recovers bz)))
  have sizec : children.length=choose (size a r) i := by
    simp [children,choices,picks_count,l,fiber_size]
  have const (b) (hb : b∈children) : band a r i b=rounded (size a r) i (parentMass a) := by
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hb
    apply same_rate
    · apply split_merge
    · rw [fiber_size,recovers,(props z).1]
  have low:=enough children (band a r i) (rounded (size a r) i (parentMass a)) (fun b hb=>Nat.le_of_eq (const b hb).symm)
  rw [sizec] at low
  have le:=restrict nc (band a r i) (ys:=B) (fun b _ _=>full b)
  exact Nat.le_trans (rounding _ _ _ (by omega) (positiveMass a hn)) (Nat.mul_le_mul_left _ (Nat.le_trans low le))

private theorem mul_total (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x=>k*f x)=k*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [cons_total,ih,Nat.mul_add]

private theorem monotone_total (xs : List α) (f g : α → Nat) (le : ∀ x∈xs,f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have t:=ih (fun x h=>le x (by simp [h]))
    have h:=le a (by simp)
    simp only [cons_total]; omega

private theorem one_spike (xs : List Nat) (nd : xs.Nodup) (q v : Nat) :
    total xs (fun i=>if i=q then v else 0)≤v := by
  have h:=restrict nd (fun i=>if i=q then v else 0) (ys:=[q]) (by
    intro x _ pos
    by_cases eq : x=q
    · simp [eq]
    · simp [eq] at pos)
  simpa [total] using h

private theorem block_out {n j} (a : Level n j) (r : Fin j) (B : List (Level n (j+1)))
    (full : ∀ b,b∈B) (hn : j<n) :
    scale*mass (size a r) ≤ parentMass a*total B (fun b=>piece a b r) := by
  let s:=size a r
  let idx:=(List.range (s-1)).map Nat.succ
  have nd : idx.Nodup := List.pairwise_map.mpr ((List.nodup_range).imp (fun ne e=>ne (Nat.succ.inj e)))
  have hlen : idx.length=s-1 := by simp [idx]
  have cnt:=enough idx (fun i=>parentMass a*total B (band a r i)) (scale*w s) (by
    intro i hi
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hi
    have vt:=List.mem_range.mp hv
    exact contribution a r B full _ (by omega) (by change v+1<s; omega) hn)
  rw [hlen,mul_total,swap] at cnt
  have lower:=monotone_total B (fun b=>total idx (fun i=>band a r i b)) (fun b=>piece a b r) (fun b _=>one_spike idx nd (size b r.castSucc) (piece a b r))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ lower)
  have eq : scale*mass s=(s-1)*(scale*w s) := by unfold mass; ac_rfl
  change scale*mass s≤_
  rw [eq]; exact cnt

theorem parent_conservation : Flow.ParentsReceive := by
  intro n j hj less a B uniqueB full
  have same := monotone_total (List.finRange j) (fun r=>scale*mass (size a r)) (fun r=>parentMass a*total B (fun b=>piece a b r))
    (fun r _=>block_out a r B full less)
  rw [mul_total,mul_total,swap,←mass_exp] at same
  have v : scale*parentMass a ≤ total B (ticket a)*parentMass a := by
    rw [Nat.mul_comm (total B _)]
    exact same
  apply Nat.le_of_not_gt
  intro gt
  have strict:=Nat.mul_lt_mul_of_pos_right gt (positiveMass a less)
  omega

end OrderHall.SplitCount

theorem OrderHall.fractional_bridge : OrderHall.fractional_bridge.Statement :=
  OrderHall.Flow.bridge_of_counts OrderHall.SplitCount.parent_conservation

namespace OrderHall.Degrees
open Hall Flow SplitCount

def allSets : List α → List (List α)
  | [] => [[]]
  | x::xs => (allSets xs).map (x::·) ++ allSets xs

private theorem sub_iff (u l : List α) : u∈allSets l ↔ u.Sublist l := by
  induction l generalizing u with
  | nil => cases u <;> simp [allSets]
  | cons x xs ih =>
    constructor
    · intro m; rcases List.mem_append.mp m with hit|rest
      · obtain ⟨t,mt,rfl⟩:=List.mem_map.mp hit
        exact ((ih t).mp mt).cons_cons x
      · exact ((ih u).mp rest).cons x
    · intro sub
      cases sub with
      | cons _ tail => exact List.mem_append.mpr (Or.inr ((ih _).mpr tail))
      | cons_cons _ tail => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,(ih _).mpr tail,rfl⟩))

private theorem nodup_sets (l : List α) (nd : l.Nodup) : (allSets l).Nodup := by
  induction l with
  | nil => simp [allSets]
  | cons x xs ih =>
    obtain ⟨fresh,nt⟩:=List.nodup_cons.mp nd
    have prev:=ih nt
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (prev.imp (fun ne eq=>ne (List.cons.inj eq).2)),prev,?_⟩
    intro a ha b hb eq
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
    subst b
    exact fresh (((sub_iff _ _).mp hb).subset (by simp))

private theorem size_sets (l : List α) : (allSets l).length=2^l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [allSets,ih,Nat.pow_succ,Nat.mul_two]

private def proper (l : List α) := (allSets l).filter (fun u=>decide (0<u.length ∧ u.length<l.length))

private theorem size_proper (l : List α) (nd : l.Nodup) (pos : 0<l.length) : (proper l).length=2^l.length-2 := by
  have full : l∈allSets l := (sub_iff _ _).mpr (List.Sublist.refl _)
  have nil : []∈allSets l := (sub_iff _ _).mpr (List.nil_sublist _)
  have nf : l∉proper l := by simp [proper]
  have nn : []∉proper l := by simp [proper]
  have d : ([]::l::proper l).Nodup := List.nodup_cons.mpr ⟨by simpa [nn] using (List.ne_nil_of_length_pos pos).symm,
    List.nodup_cons.mpr ⟨nf,List.Pairwise.filter _ (nodup_sets l nd)⟩⟩
  have perm:=(List.perm_ext_iff_of_nodup (nodup_sets l nd) d).mpr (by
    intro u
    simp only [List.mem_cons]
    constructor
    · intro m; by_cases e : u=[]
      · exact Or.inl e
      · by_cases same : u=l
        · exact Or.inr (Or.inl same)
        · have sub:=(sub_iff _ _).mp m
          have len:=sub.length_le
          have ne : u.length≠l.length := fun h=>same (sub.eq_of_length h)
          exact Or.inr (Or.inr (List.mem_filter.mpr ⟨m,decide_eq_true ⟨List.length_pos_iff.mpr e,by omega⟩⟩))
    · rintro (rfl|rfl|m);exact nil;exact full;exact (List.mem_filter.mp m).1)
  have h:=perm.length_eq; rw [size_sets] at h
  simp only [List.length_cons] at h; omega

private theorem recover {n j} (b : Level n (j+1)) (r : Fin j) (x : Fin n) :
    place (merge b r) r (fiber b r.castSucc) x=b.val x := by
  have ce : collapse r (place (merge b r) r (fiber b r.castSucc) x)=collapse r (b.val x) := by apply SplitCount.collapses
  by_cases l : b.val x=r.castSucc
  · rw [l]; apply (SplitCount.left_iff _ _ _ _).mpr
    exact ⟨by change collapse r (b.val x)=r; rw [l,←embed_self]; apply collapse_embed,mem_fiber.mpr l⟩
  by_cases s : b.val x=r.succ
  · rw [s]; apply (SplitCount.right_iff _ _ _ _).mpr
    exact ⟨by change collapse r (b.val x)=r; rw [s]; apply Fin.ext; simp [collapse,show ¬r.val+1≤r.val by omega],fun m=>l (mem_fiber.mp m)⟩
  rcases collapse_cases r _ _ ce with eq|⟨_,h⟩|⟨_,h⟩
  · exact eq
  · exact False.elim (s h)
  · exact False.elim (l h)

private theorem left_sub {n j} (b : Level n (j+1)) (r : Fin j) :
    (fiber b r.castSucc).Sublist (fiber (merge b r) r) := by
  let p:=fun x=>decide (b.val x=r.castSucc)
  let q:=fun x=>decide ((merge b r).val x=r)
  have implies (x) (h : p x) : q x := by
    have eq:=of_decide_eq_true h
    apply decide_eq_true
    change collapse r (b.val x)=r
    rw [eq,←embed_self];apply collapse_embed
  have aux (xs : List (Fin n)) : (xs.filter p).Sublist (xs.filter q) := by
    induction xs with
    | nil => exact List.Sublist.refl _
    | cons x xs ih =>
      cases hp : p x with
      | true => simpa [hp,implies x hp] using ih.cons_cons x
      | false =>
        cases hq : q x
        · simpa [hp,hq] using ih
        · simpa [hp,hq] using ih.cons x
  exact aux _

private theorem card_into {α β} (l : List α) (a : List β) (nd : l.Nodup)
    (f : {x//x∈l} → β) (mem : ∀ z,f z∈a) (inj : ∀ z y,f z=f y → z.val=y.val) : l.length≤a.length := by
  have orig : (l.attach.map Subtype.val).Nodup := by simpa using nd
  have mapped : (l.attach.map f).Nodup:=List.pairwise_map.mpr ((List.pairwise_map.mp orig).imp (fun ne eq=>ne (inj _ _ eq)))
  have h:=mapped.length_le_of_subset (l₂:=a) (by intro z hz; obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz;exact mem t)
  simpa using h

noncomputable def kids {n j} (a : Level n j) (r : Fin j) (B : List (Level n (j+1))) : List (Level n (j+1)) := by
  classical
  exact B.filter (fun b=>decide (merge b r=a))

theorem count_kids {n j} (a : Level n j) (r : Fin j) (B : List (Level n (j+1)))
    (ndB : B.Nodup) (full : ∀ b,b∈B) : (kids a r B).length=2^(size a r)-2 := by
  classical
  let l:=fiber a r
  let P:=proper l
  let K:=kids a r B
  have nd : l.Nodup:=List.Pairwise.filter _ (List.nodup_finRange _)
  have sp : 0<l.length := by rw [←fiber_size];apply size_pos
  have mk (z : {x//x∈P}) : z.val.Sublist l ∧ 0<z.val.length ∧ z.val.length<l.length := by
    have h:=List.mem_filter.mp z.property
    exact ⟨(sub_iff _ _).mp h.1,of_decide_eq_true h.2⟩
  let make (z : {x//x∈P}) := splitPart a r z.val (mk z).1.subset (mk z).2.1 (mk z).2.2
  have back (z : {x//x∈P}) : fiber (make z) r.castSucc=z.val := split_left _ _ _ _ _ _ (canonical (mk z).1 nd)
  have low:=card_into P K (List.Pairwise.filter _ (nodup_sets _ nd)) make (by
    intro z; apply List.mem_filter.mpr; exact ⟨full _,decide_eq_true (split_merge _ _ _ _ _ _)⟩) (by
    intro z y e; exact (back z).symm.trans ((congrArg (fun b=>fiber b r.castSucc) e).trans (back y)))
  have parent (z : {b//b∈K}) : merge z.val r=a := of_decide_eq_true (List.mem_filter.mp z.property).2
  let decode (z : {b//b∈K}) := fiber z.val r.castSucc
  have hi:=card_into K P (List.Pairwise.filter _ ndB) decode (by
    intro z
    have sub:=left_sub z.val r
    rw [parent z] at sub
    apply List.mem_filter.mpr
    refine ⟨(sub_iff _ _).mpr sub,decide_eq_true ?_⟩
    have pair:=merged_pair z.val r
    rw [parent z] at pair
    have left:=size_pos z.val r.castSucc
    have right:=size_pos z.val r.succ
    change 0<(fiber z.val r.castSucc).length ∧ (fiber z.val r.castSucc).length<(fiber a r).length
    rw [←fiber_size,←fiber_size];omega) (by
    intro z y e; apply Subtype.ext; funext x
    have lz:=recover z.val r x
    have ly:=recover y.val r x
    rw [parent z] at lz; rw [parent y] at ly
    change fiber z.val r.castSucc=fiber y.val r.castSucc at e
    rw [e] at lz
    exact lz.symm.trans ly)
  rw [fiber_size]
  exact (Nat.le_antisymm hi low).trans (size_proper l nd sp)

end OrderHall.Degrees

namespace OrderHall.Degrees
open Hall Flow SplitCount

noncomputable def arc {n j} (pay : Nat → Nat) (a : Level n j) (b : Level n (j+1)) : Nat := by
  classical
  exact total (List.finRange j) (fun r=>if merge b r=a then pay (size a r) else 0)

private theorem positive_arc {n j} (f) (a : Level n j) (b : Level n (j+1)) (h : 0<arc f a b) : Step n j a b := by
  classical
  apply Classical.byContradiction
  intro no
  have eq : arc f a b=0 := by
    unfold arc
    rw [total_congr _ (g:=fun _=>0) (by intro r _;have neq : merge b r≠a := fun e=>no (e ▸ merge_step b r);simp [neq]),zero_total]
  omega

private theorem collect (xs : List α) (p : α → Bool) (v : Nat) :
    total xs (fun x=>if p x then v else 0)=(xs.filter p).length*v := by
  induction xs with
  | nil => simp [total]
  | cons a as ih => cases h : p a <;> simp [cons_total,h,ih,Nat.add_mul,Nat.add_comm]

private theorem arc_out {n j} (f) (a : Level n j) (B : List (Level n (j+1))) (nd : B.Nodup) (all : ∀ b,b∈B) :
    total B (arc f a)=total (List.finRange j) (fun r=>(2^size a r-2)*f (size a r)) := by
  classical
  unfold arc;rw [swap]
  apply total_congr
  intro r _
  have z:=collect B (fun b=>decide (merge b r=a)) (f (size a r))
  simpa [kids] using z.trans (congrArg (·*f (size a r)) (count_kids a r B nd all))

private theorem arc_in {n j} (f) (b : Level n (j+1)) (A : List (Level n j)) (nd : A.Nodup) (all : ∀ a,a∈A) :
    total A (fun a=>arc f a b) = total (List.finRange j) (fun r=>f (size b r.castSucc+size b r.succ)) := by
  classical
  unfold arc;rw [swap]
  apply total_congr
  intro r _
  rw [←merged_pair b r]
  apply Eq.trans _ (delta A (merge b r) (f (size (merge b r) r)) nd (all _))
  apply total_congr
  intro a _
  by_cases eq : a=merge b r
  · subst a;simp
  · simp [eq,Ne.symm eq]

private theorem excess_list (xs : List α) (f : α → Nat) (pos : ∀ x∈xs,0<f x) :
    total xs (fun x=>f x-1)+xs.length=total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p:=pos x (by simp)
    have t:=ih (fun y hy=>pos y (by simp [hy]))
    simp only [cons_total,List.length_cons];omega

private theorem excess {n j} (a : Level n j) :
    total (List.finRange j) (fun r=>size a r-1)+j=n := by
  have e:=excess_list (List.finRange j) (size a) (fun i _=>size_pos a i)
  have sum : total (List.finRange j) (size a)=n := by
    have eq : total (List.finRange j) (size a)=(profile a).sum := by simp [total,List.finRange,profile,List.map_ofFn,Function.comp_def]
    exact eq.trans (profile_sum a)
  simpa [sum] using e

private theorem mono (xs : List α) (f g : α → Nat) (le : ∀ x∈xs,f x≤g x) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le x (by simp)) (ih (fun y hy=>le y (by simp [hy])))

private theorem times (xs : List α) (c : Nat) (f : α → Nat) : total xs (fun x=>c*f x)=c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a as ih => simp only [cons_total,Nat.mul_add,ih]

private theorem pow_lower (s : Nat) : 2*(s-1)≤2^s-2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    cases s with
    | zero => decide
    | succ s =>
      have pos:=Nat.two_pow_pos (s+1)
      have big : 2≤2^(s+1) := by rw [Nat.pow_succ];have:=Nat.two_pow_pos s;omega
      rw [Nat.pow_succ]
      omega

theorem up_by_degree {n j} (hj : 0<j) (le : 3*j≤2*n) : Up n j := by
  obtain ⟨A,na,fullA⟩:=Listing.levels n j
  obtain ⟨B,nb,fullB⟩:=Listing.levels n (j+1)
  let f:=arc (fun _=>1) (n:=n) (j:=j)
  have outgoing (a) : j≤total B (f a) := by
    change j≤total B (arc _ a)
    rw [arc_out _ a B nb fullB]
    have t:=mono (List.finRange j) (fun r=>2*(size a r-1)) (fun r=>(2^size a r-2)*1)
      (fun r _=>by simpa using pow_lower (size a r))
    rw [times] at t
    have e:=excess a
    omega
  have incoming (b) : total A (fun a=>f a b)≤j := by
    change total A (fun a=>arc _ a b)≤j
    rw [arc_in _ b A na fullA]
    simp [total,List.map_const',List.sum_replicate_nat]
  obtain ⟨m⟩:=weighted (R:=Step n j) na nb f j hj (fun a _=>outgoing a) (fun b _=>incoming b) (fun a _ b _ h=>positive_arc _ a b h)
  exact ⟨fun a=>m.pick a (fullA a),fun x y e=>m.unique x y _ _ e,fun x=>m.allowed x _⟩

private theorem parent_cost (s : Nat) : (2^s-2)*(5-s)≤6*(s-1) := by
  rcases Nat.lt_or_ge s 5 with lo|hi
  · have cases : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by omega
    rcases cases with h|h|h|h|h <;> subst s <;> decide
  · rw [Nat.sub_eq_zero_of_le hi,Nat.mul_zero];exact Nat.zero_le _

private theorem projection {j} (h : Fin j → Fin (j+1)) (inj : ∀ x y,h x=h y → x=y) (f : Fin (j+1)→Nat) :
    total (List.finRange j) (fun i=>f (h i))≤total (List.finRange (j+1)) f := by
  have nd : ((List.finRange j).map h).Nodup:=List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e=>ne (inj _ _ e)))
  have bound:=restrict nd f (ys:=List.finRange (j+1)) (fun y _ _=>List.mem_finRange y)
  simpa [total,List.map_map,Function.comp_def] using bound

theorem down_by_small_pairs {n j} (lt : j<n) (lim : 8*(n-j)≤3*j+2) : Down n j := by
  obtain ⟨A,na,fullA⟩:=Listing.levels n j
  obtain ⟨B,nb,fullB⟩:=Listing.levels n (j+1)
  let pay:=fun s=>5-s
  let f:=arc pay (n:=n) (j:=j)
  have into_parent (a) : total B (f a)≤6*(n-j) := by
    change total B (arc pay a)≤_
    rw [arc_out pay a B nb fullB]
    have hi:=mono (List.finRange j) _ _ (fun r _=>parent_cost (size a r))
    rw [times] at hi
    have e:=excess a
    dsimp [pay]
    omega
  have from_child (b : Level n (j+1)) : 6*(n-j)≤total A (fun a=>f a b) := by
    change _≤total A (fun a=>arc pay a b)
    rw [arc_in pay b A na fullA]
    let v:=fun i=>size b i-1
    let pair:=fun i : Fin j=>pay (size b i.castSucc+size b i.succ)
    have enough3:=enough (List.finRange j) (fun i=>pair i+(v i.castSucc+v i.succ)) 3 (by
      intro i _
      have lp:=size_pos b i.castSucc
      have rp:=size_pos b i.succ
      dsimp [pair,pay,v];omega)
    simp only [List.length_finRange,add_total] at enough3
    have first:=projection (j:=j) Fin.castSucc (fun _ _ e=>Fin.castSucc_inj.mp e) v
    have second:=projection Fin.succ (fun x y e=>Fin.succ_inj.mp e) v
    have e:=excess b
    change total (List.finRange (j+1)) v+(j+1)=n at e
    change 6*(n-j)≤total (List.finRange j) pair
    omega
  obtain ⟨m⟩:=weighted (R:=fun b a=>Step n j a b) nb na (fun b a=>f a b) (6*(n-j)) (by omega)
    (fun b _=>from_child b) (fun a _=>into_parent a) (fun b _ a _ h=>positive_arc _ a b h)
  exact ⟨fun b=>m.pick b (fullB b),fun x y e=>m.unique x y _ _ e,fun b=>m.allowed b _⟩
end OrderHall.Degrees

theorem OrderHall.other_ranks_33 : OrderHall.other_ranks_33.Statement := by
  intro j hj top skip
  by_cases lower : j<24
  · simp only [Toward,lower,ite_true]
    exact Degrees.up_by_degree (by omega) (by omega)
  · simp only [Toward,lower,ite_false]
    exact Degrees.down_by_small_pairs top (by omega)

theorem OrderHall.map_to_peak {n p : Nat} (hp : 1≤p) (pn : p≤n) (towards : ∀ j, 1≤j → j<n → Toward n p j)
    (m : Nat) (A : Fin m → Part n) (anti : ∀ i j, i≠j → ¬Refines (A i) (A j)) :
    ∃ f : Fin m → Level n p, Inj f := by
  have up (j) (hj : 1≤j) (lo : j<p) : Up n j := by
    simpa [Toward,lo] using towards j hj (by omega)
  have down (j) (lo : p≤j) (hi : j<n) : Down n j := by
    have ne : ¬ j<p := by omega
    simpa [Toward,ne] using towards j (by omega) hi
  obtain ⟨cover⟩:=ChainProof.higherTo hp (ChainProof.lowerTo up 1 (by omega) hp) down n pn (by omega)
  have lim (i : Fin m) := ChainProof.bounds (by omega : 1≤n) (A i)
  let f (i : Fin m) := cover.label (A i).blocks (lim i).1 (lim i).2 (A i).assignment
  refine ⟨f,?_⟩
  intro i j e
  apply Classical.byContradiction
  intro ne
  by_cases le : (A i).blocks≤(A j).blocks
  · exact anti j i (Ne.symm ne) (cover.linked _ _ _ _ _ _ _ _ le e)
  · exact anti i j ne (cover.linked _ _ _ _ _ _ _ _ (by omega) e.symm)


theorem OrderHall.antichain_into_24 (m : Nat) (A : Fin m → Part 33) (anti : ∀ i j, i≠j → ¬Refines (A i) (A j)) :
    ∃ f : Fin m → Level 33 24, Inj f := by
  apply map_to_peak (by decide) (by decide) _ m A anti
  intro j lo hi
  by_cases eq : j=23
  · subst j
    exact fractional_bridge 33 23 (by decide) (by decide) load_33
  · exact other_ranks_33 j lo hi eq

theorem OrderHall.order_33 : OrderHall.order_33.Statement := by
  intro m A anti
  exact ⟨24,by decide,by decide,antichain_into_24 m A anti⟩

