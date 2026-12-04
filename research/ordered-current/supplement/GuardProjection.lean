import Std

/- The guard procedure can inspect from either end. These identities use
ordered lists, arbitrarily many sites, and arbitrary (even asymmetric)
rational continuation functions. They are not an independence hypothesis
on the physical cut masks; only the independent auxiliary clocks use them. -/
namespace GuardProjection

def E (p : Rat) : Nat → (List Bool → Rat) → Rat
  | 0, f => f []
  | m+1, f => (1-p)*E p m (fun s => f (false::s)) + p*E p m (fun s => f (true::s))

theorem linear (p a b : Rat) (m : Nat) (f g : List Bool → Rat) :
    E p m (fun s => a*f s+b*g s) = a*E p m f+b*E p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    change (1-p)*E p m (fun s => a*f (false::s)+b*g (false::s)) +
      p*E p m (fun s => a*f (true::s)+b*g (true::s)) = _
    rw [ih,ih]
    simp only [E]
    grind

theorem snoc (p : Rat) (m : Nat) (f : List Bool → Rat) :
    E p (m+1) f = (1-p)*E p m (fun s => f (s++[false])) +
      p*E p m (fun s => f (s++[true])) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change (1-p)*E p (m+1) (fun s => f (false::s)) +
      p*E p (m+1) (fun s => f (true::s)) = _
    rw [ih (fun s => f (false::s)),ih (fun s => f (true::s))]
    simp only [E,List.cons_append]
    grind

theorem reflection (p : Rat) (m : Nat) (f : List Bool → Rat) :
    E p m (fun s => f s.reverse) = E p m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change (1-p)*E p m (fun s => f (false::s).reverse) +
      p*E p m (fun s => f (true::s).reverse) = _
    simp only [List.reverse_cons]
    rw [ih (fun s => f (s++[false])),ih (fun s => f (s++[true]))]
    exact (snoc p m f).symm

def scanL (f : List Bool → Rat) : List Bool → Rat
  | [] => 1
  | false::xs => scanL f xs
  | true::xs => f xs

def scanR (f : List Bool → Rat) (xs : List Bool) : Rat :=
  scanL (fun s => f s.reverse) xs.reverse

theorem scanReflectPay (p : Rat) (m : Nat) (f : List Bool → Rat) :
    E p m (scanL (fun s => f s.reverse)) = E p m (scanL f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (1-p)*E p m (scanL (fun s => f s.reverse))+
      p*E p m (fun s => f s.reverse) = (1-p)*E p m (scanL f)+p*E p m f
    rw [ih,reflection]

/-- The two actual guarded ends have identical continuation expectation,
even if the continuation function on the residual list is asymmetric. -/
theorem scanEither (p : Rat) (m : Nat) (f : List Bool → Rat) :
    E p m (scanR f) = E p m (scanL f) := by
  unfold scanR
  rw [reflection,scanReflectPay]

def channel (a b : Rat) : List Bool → (List Bool → Rat) → Rat
  | [], f => f []
  | x::xs, f =>
    let v := if x then b else a
    (1-v)*channel a b xs (fun s => f (false::s)) +
      v*channel a b xs (fun s => f (true::s))

/-- Starting with independent occupancy p, independently updating each bit
with transition probabilities a and b sends the product law to the product
law at (1-p)*a+p*b. No symmetry assumption on the observable is needed. -/
theorem productTransition (p a b : Rat) (m : Nat) (f : List Bool → Rat) :
    E p m (fun s => channel a b s f) = E ((1-p)*a+p*b) m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change (1-p)*E p m (fun s => (1-a)*channel a b s (fun t => f (false::t)) +
      a*channel a b s (fun t => f (true::t))) +
      p*E p m (fun s => (1-b)*channel a b s (fun t => f (false::t)) +
      b*channel a b s (fun t => f (true::t))) = _
    rw [linear,linear,ih,ih]
    simp only [E]
    grind

/-- If p=(2+x)/3 and lambda is the elapsed-time decay, then the updated
product parameter is (2+x*lambda)/3, matching the scalar guard recursion. -/
theorem centeredTransition (x l : Rat) :
    (1-(2+x)/3)*((2-2*l)/3) + (2+x)/3*((2+l)/3) = (2+x*l)/3 := by grind

/-- Coefficient of x^j in the ordered product expectation multiplied by 3^m:
the false and true head contributions have multipliers (1-x) and (2+x).
The same harmless common factor is present on both sides of a resolvent. -/
def coeff : Nat → Nat → (List Bool → Rat) → Rat
  | 0, 0, f => f []
  | 0, _+1, _ => 0
  | m+1, 0, f =>
    coeff m 0 (fun s => f (false::s))+2*coeff m 0 (fun s => f (true::s))
  | m+1, j+1, f =>
    coeff m (j+1) (fun s => f (false::s))+2*coeff m (j+1) (fun s => f (true::s))
      - coeff m j (fun s => f (false::s))+coeff m j (fun s => f (true::s))

theorem coeffLin (m j : Nat) (a b : Rat) (f g : List Bool → Rat) :
    coeff m j (fun s => a*f s+b*g s) = a*coeff m j f+b*coeff m j g := by
  induction m generalizing j f g with
  | zero => cases j <;> simp [coeff] <;> grind
  | succ m ih =>
    cases j <;> simp only [coeff,ih] <;> grind

theorem coeffAgrees (m j : Nat) (f g : List Bool → Rat)
    (eqv : ∀ s, s.length = m → f s=g s) : coeff m j f = coeff m j g := by
  induction m generalizing j f g with
  | zero =>
    cases j with
    | zero => exact eqv [] rfl
    | succ j => rfl
  | succ m ih =>
    have ff (k : Nat) := ih k (fun s => f (false::s)) (fun s => g (false::s))
      (fun s hs => eqv (false::s) (by simp [hs]))
    have tt (k : Nat) := ih k (fun s => f (true::s)) (fun s => g (true::s))
      (fun s hs => eqv (true::s) (by simp [hs]))
    cases j <;> simp only [coeff,ff,tt]

/-- Twice the independent envelope generator. Zero-to-one at rate 2, one-
to-zero at rate 1. The unnecessary factors of one expose the linear forms. -/
def gen : List Bool → (List Bool → Rat) → Rat
  | [], _ => 0
  | false::xs, f => 1*gen xs (fun s => f (false::s))+2*((-1)*f (false::xs)+1*f (true::xs))
  | true::xs, f => 1*gen xs (fun s => f (true::s))+1*(1*f (false::xs)+(-1)*f (true::xs))

private theorem low (m j : Nat) (f : List Bool → Rat) :
    coeff m j (fun s => gen (false::s) f) =
    coeff m j (fun s => gen s (fun t => f (false::t))) +
      2*(coeff m j (fun s => f (true::s))-coeff m j (fun s => f (false::s))) := by
  simp only [gen,coeffLin]
  grind

private theorem high (m j : Nat) (f : List Bool → Rat) :
    coeff m j (fun s => gen (true::s) f) =
    coeff m j (fun s => gen s (fun t => f (true::t))) +
      coeff m j (fun s => f (false::s))-coeff m j (fun s => f (true::s)) := by
  simp only [gen,coeffLin]
  grind

/-- The generator acts diagonally on the projection of *any* observable,
not just on one product eigenfunction. All degrees, all ordered lengths. -/
theorem generatorCoeff (m j : Nat) (f : List Bool → Rat) :
    coeff m j (fun s => gen s f) = -3*(j : Rat)*coeff m j f := by
  induction m generalizing j f with
  | zero => cases j <;> simp [coeff,gen]
  | succ m ih =>
    cases j <;> simp only [coeff,low,high,ih] <;> grind

/-- Any literal Dirichlet solution (4I-2M)w=2f on all bit patterns of the
specified length therefore has coefficient multiplier 2/(4+3j). -/
theorem resolventCoeff (m j : Nat) (w f : List Bool → Rat)
    (row : ∀ s, s.length=m → 4*w s-gen s w=2*f s) :
    (4+3*(j : Rat))*coeff m j w = 2*coeff m j f := by
  have h := coeffAgrees m j (fun s => 4*w s+(-1)*gen s w) (fun s => 1*f s+1*f s)
    (fun s hs => by have := row s hs; grind)
  simp only [coeffLin,generatorCoeff] at h
  grind

end GuardProjection
