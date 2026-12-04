import Std

namespace AnchorIdentity
variable {α : Type} (v : α → α → Int)

def sums (f : α → Int) (xs : List α) : Int := (xs.map f).sum
private theorem sum_add (f g : α → Int) (xs : List α) :
    sums (fun a => f a + g a) xs = sums f xs + sums g xs := by
  induction xs with
  | nil => simp [sums]
  | cons a xs ih =>
    change (f a+g a)+sums (fun a => f a+g a) xs =
      (f a+sums f xs)+(g a+sums g xs)
    omega
private theorem sum_app (f : α → Int) (p q : List α) :
    sums f (p++q)=sums f p+sums f q := by simp [sums,List.sum_append]
private theorem sum_le {f g : α → Int} (h : ∀ a, f a ≤ g a) (xs : List α) :
    sums f xs ≤ sums g xs := by
  induction xs with
  | nil => simp [sums]
  | cons a xs ih =>
    change f a+sums f xs ≤ g a+sums g xs
    have := h a
    omega

-- Only a first mark at l or r can choose this boundary. Other anchors on
-- the left count for r; other anchors on the right count for l.
def edge (l r : α) (front back : List α) :=
  v l r+v r l+sums (v r) front+sums (v l) back

theorem both_orientations (l r : α) (front back : List α) :
    edge v l r front back + edge v r l front back =
    2*(v l r+v r l)+sums (fun z => v l z+v r z) (front++back) := by
  rw [sum_app, sum_add, sum_add]
  unfold edge
  omega

theorem every_edge_lower_bound (l r : α) (front back : List α) :
    v l r+v r l+sums (fun z => min (v l z) (v r z)) (front++back) ≤
        edge v l r front back := by
  rw [sum_app]
  unfold edge
  have h := sum_le (fun z => Int.min_le_right (v l z) (v r z)) front
  have k := sum_le (fun z => Int.min_le_left (v l z) (v r z)) back
  omega

def pairs : List α → Int
  | [] => 0
  | a::xs => pairs xs + sums (v a) xs + sums (fun z => v z a) xs

def edges (pre : List α) : List α → Int
  | [] => 0
  | [_] => 0
  | a::b::xs => edge v a b pre xs + edges (a::pre) (b::xs)

theorem boundary_mass (a : α) (xs pre : List α) :
    edges v pre (a::xs) =
        pairs v (a::xs) + sums (fun b => sums (v b) pre) xs := by
  induction xs generalizing a pre with
  | nil => simp [edges,pairs,sums]
  | cons b xs ih =>
    rw [edges, ih]
    change edge v a b pre xs +
        (pairs v (b::xs)+sums (fun z => v z a+sums (v z) pre) xs) =
        (pairs v (b::xs)+(v a b+sums (v a) xs)+(v b a+sums (fun z => v z a) xs)) +
          (sums (v b) pre+sums (fun z => sums (v z) pre) xs)
    rw [sum_add]
    unfold edge
    omega

theorem row_total (ys : List α) : edges v [] ys = pairs v ys := by
  cases ys with
  | nil => rfl
  | cons a xs =>
    rw [boundary_mass]
    have h : sums (fun (_ : α) => (0:Int)) xs = 0 := by
      induction xs with
      | nil => rfl
      | cons z zs ih => simpa [sums] using ih
    change pairs v (a::xs)+sums (fun (_ : α) => 0) xs = pairs v (a::xs)
    omega
end AnchorIdentity
