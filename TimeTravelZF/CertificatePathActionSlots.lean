import TimeTravelZF.CertificatePathActionCancel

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

variable {p : Params n}

open Pattern (width)
open Template.Standard (Admissible)

def nextBound (d : Term n) : Proof Δ (lower (.unary .succ d) d) :=
  withinOf ((addSucc d .zero).eqTrans (mapOne .succ (addZero d)))

def depthBound (x : Term n) (m j : Nat) (le : j ≤ m) :
    Proof Δ (lower (width x m) (.numeral j)) := by
  match m, j with
  | _, 0 => exact withinFromSub (zeroSub _)
  | m+1, j+1 => exact incBound (depthBound x m j (Nat.le_of_succ_le_succ le))
  | 0, j+1 => omega

def roomEq (w d : Term n) (m : Nat) :
    Proof Δ (.eq (Descent.room w (width d m)) (width (Descent.room w d) m)) := by
  match m with
  | 0 => exact .refl _
  | m+1 => exact (addSucc w (width d m)).eqTrans (mapOne .succ (roomEq w d m))

def lifted {k : Nat} (d : Term n) (xs : Fin k → Term n) : Pattern.Slots n k :=
  fun m i => raised (width d m) (xs i)

def admissible {k : Nat} {xs : Fin k → Term n} (d : Term n)
    (h : ∀ i, Proof Δ (expression w (xs i))) : Admissible Δ (lifted d xs) (Descent.room w d) where
  valid m i := (mapTwo Expression.valid (.refl _) (roomEq w d m).symmEq).eqTrans
    (Instancing.raiseOk (xs i) (width d m) (h i))
  stable := {
    shift := fun m j le i => shift (depthBound d m j le) (h i)
    subst := fun m j le i t => cancel t (depthBound d m j le) (h i)
  }

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion