import TimeTravelZF.BoundaryTIOraclePack
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

open TreeScan.Travel (fst snd)
open TreeScan.Travel
variable {s : Bool} {x y z : Term n}

variable {key : Term n} {k i j : Nat}

def outcome (A : Signed.Formula) (key x q r : Term n) :=
  record A key q r (vector (width A) x)

def request (A : Signed.Formula) (key x q : Term n) :=
  next A key (vector (width A) x) q

def resolve (A : Signed.Formula) (key x q : Term n) :
    Proof Δ (.imp (oracle A key x) (request A key x q)) :=
  total A key q _

theorem vectorRise (d : Nat) (x : Term n) : (vector d x).map rise = vector d (rise x) := by
  induction d generalizing x <;> simp [vector,rise,fst,snd, *]

def run {R : Formula n} (ok : Proof Δ (oracle A key x)) (q : Term n)
    (body : Proof (outcome A (rise key) (rise x) (rise q) (.var 0) :: Δ.map Formula.weaken)
      R.weaken) : Proof Δ R := by
  refine useAnswer (A := A) (key := key) (xs := vector (width A) x) ok q ?_
  rw [vectorRise]
  exact body

def witness (parent : (table A)[i]? = some ⟨true,.ex B⟩)
    (child : (table A)[j]? = some ⟨true,B⟩)
    (ok : Proof Δ (outcome A (.numeral i) x q r)) :
    Proof Δ (oracle A (.numeral j) (TreeScan.Travel.pair r x)) :=
  pushChild child (resultAt parent (.refl _) ok)

def challenge (parent : (table A)[i]? = some ⟨false,.ex B⟩)
    (child : (table A)[j]? = some ⟨false,B⟩)
    (ok : Proof Δ (outcome A (.numeral i) x q r)) :
    Proof Δ (oracle A (.numeral j) (TreeScan.Travel.pair q x)) :=
  pushChild child (resultAt parent (.refl _) ok)

end TimeTravelZF.Inaccessible.Induction.Answers
