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

