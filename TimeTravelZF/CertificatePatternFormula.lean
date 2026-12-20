import TimeTravelZF.CertificatePatternTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Pattern
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m r : Nat} {Δ : List (Formula n)} {w x y : Term n}

/-! A slot supplies the code of its term under every number of binders.
The slot for a bound variable introduced here has index d after d more binders. -/
def width (w : Term n) (d : Nat) := Nat.repeat (Term.unary .succ) d w
def Slots (n m : Nat) := Nat → Fin m → Term n
def Valid (Δ : List (Formula n)) (w : Term n) (σ : Slots n m) :=
  ∀ d i, Proof Δ (expression (width w d) (σ d i))

def extend (σ : Slots n m) : Slots n (m+1) :=
  fun d => Fin.cases (cons .zero (.numeral d)) (σ (d+1))

theorem widthNext (w : Term n) (d : Nat) :
    width (.unary .succ w) d = width w (d+1) := Descent.bumpNext d w

def slotRoom (w : Term n) (d : Nat) :
    Proof Δ (lower (width (.unary .succ w) d) (.unary .succ (.numeral d))) := by
  match d with
  | 0 => exact withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w)))
  | d+1 => exact TreeScan.incBound (slotRoom w d)

def extendOk {σ : Slots n m} (ok : Valid Δ w σ) :
    Valid Δ (.unary .succ w) (extend σ) := by
  intro d i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact variableOk (slotRoom w d)
  · rw [widthNext]
    exact ok (d+1) j

def form : {m : Nat} → Slots n m → Formula m → Term n
  | _, _, .falsum => bottom
  | _, σ, .eq a b => equals (expr (σ 0) a) (expr (σ 0) b)
  | _, σ, .conj a b => Assembly.conj (form σ a) (form σ b)
  | _, σ, .imp a b => arrow (form σ a) (form σ b)
  | _, σ, .all a => cons (.numeral 4) (form (extend σ) a)
  | _, σ, .ex a => cons (.numeral 5) (form (extend σ) a)

def formProof {m : Nat} {w : Term n} {σ : Slots n m} (ok : Valid Δ w σ) (A : Formula m) :
    Proof Δ (well w (form σ A)) := by
  match A with
  | .falsum => exact bottomOk w
  | .eq a b => exact equalsOk (exprProof _ (ok 0) a) (exprProof _ (ok 0) b)
  | .conj a b => exact andOk (formProof ok a) (formProof ok b)
  | .imp a b => exact arrowOk (formProof ok a) (formProof ok b)
  | .all a => exact allOk (formProof (extendOk ok) a)
  | .ex a => exact exOk (formProof (extendOk ok) a)

end TimeTravelZF.Arithmetic.Certificate.Pattern