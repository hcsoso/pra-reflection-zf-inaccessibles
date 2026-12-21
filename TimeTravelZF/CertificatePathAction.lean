import TimeTravelZF.CertificatePathFusion

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (count)


open Recover (ref)
open Walk (Action)
open TreeScan (incBound withinFromSub extendBound)
open Lifting (appShape appParts appBound termCases classify listEq listTail moveCount ensure flagLive)
variable {t j : Term n} {bck : Bool}

structure Params (n : Nat) where
  w : Term n
  d : Term n
  j : Term n
  t : Term n

variable {p : Params n}

def op (bck : Bool) (p : Params n) : Action n := if bck then .inst p.t else .shift
def height (bck : Bool) (d : Term n) := if bck then Term.unary .succ d else d

def lhsT (bck : Bool) (p : Params n) (x : Term n) :=
  (op bck p).term p.j (raised (height bck p.d) x)
def rhsT (bck : Bool) (p : Params n) (x : Term n) := raised (height (!bck) p.d) x
def lhsV (bck : Bool) (p : Params n) (x : Term n) :=
  (op bck p).vector p.j (vector (height bck p.d) x)
def rhsV (bck : Bool) (p : Params n) (x : Term n) := vector (height (!bck) p.d) x

def eqT (bck : Bool) (p : Params n) (x : Term n) := Formula.eq (lhsT bck p x) (rhsT bck p x)
def eqV (bck : Bool) (p : Params n) (x : Term n) := Formula.eq (lhsV bck p x) (rhsV bck p x)
def termClaim (bck : Bool) (p : Params n) (x : Term n) := Formula.imp (expression p.w x) (eqT bck p x)
def argsClaim (bck : Bool) (p : Params n) (x : Term n) :=
  Formula.imp (nonzeroTerm (count x p.w)) (eqV bck p x)
def claim (bck : Bool) (p : Params n) (x : Term n) :=
  Formula.conj (termClaim bck p x) (argsClaim bck p x)

structure Earlier (Δ : List (Formula n)) (bck : Bool) (p : Params n) (x : Term n) where
  le : Proof Δ (lower p.d p.j)
  all : ∀ {Γ : List (Formula n)}, (∀ {A}, Proof Δ A → Proof Γ A) →
    ∀ {y : Term n}, Proof Γ (lower x (.unary .succ y)) → Proof Γ (claim bck p y)

def Earlier.push (H : Formula n) (h : Earlier Δ bck p x) : Earlier (H :: Δ) bck p x :=
  ⟨PRA.under _ h.le, fun f => h.all (fun r => f (PRA.under _ r))⟩

def changeEarlier (e : Proof Δ (.eq x y)) (h : Earlier Δ bck p x) : Earlier Δ bck p y :=
  ⟨h.le,
    fun {_} f {_} l => h.all f (TreeScan.replaceBound (f e).symmEq (.refl _) l)⟩

def Case (bck : Bool) (p : Params n) (x : Term n) (P : Bool → Params n → Term n → Formula n) :=
  ∀ {Γ : List (Formula n)}, Earlier Γ bck p x → Proof Γ (P bck p x)

def atRef (bck : Bool) (x : Term n) (h : Proof Δ (lower p.d p.j)) :
    Proof Δ (eqT bck p (ref x)) := by
  have k := extendBound (withinOf (addComm p.d x)) h
  cases bck with
  | false =>
    exact (Template.Root.congr .shift p.j (raiseRef p.d x)).eqTrans
      ((Recover.shiftHigh k).eqTrans ((mapTwo .nodeCode (.refl _) (addSucc x p.d).symmEq).eqTrans
        (raiseRef _ _).symmEq))
  | true =>
    have l := TreeScan.replaceBound (addSucc x p.d).symmEq (.refl _) (incBound k)
    exact (Template.Root.congr (.inst p.t) p.j (raiseRef (.unary .succ p.d) x)).eqTrans
      ((Instancing.substHigh p.t l).eqTrans ((mapTwo .nodeCode (.refl _)
        ((mapOne .pred (addSucc x p.d)).eqTrans (predSucc _))).eqTrans (raiseRef _ _).symmEq))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion