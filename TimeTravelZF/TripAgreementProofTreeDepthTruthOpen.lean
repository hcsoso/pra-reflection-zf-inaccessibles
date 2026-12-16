import TimeTravelZF.TripAgreementProofTreeDepthTruth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

/-- The actual witness comes from the evidence. It is not chosen
afresh when we check a numerical existential. -/
def body (z x : Term n) := opened (tl z) (lhs x)
def witnessed (w f x : Term n) := fact (body (code w f) x)

def moveBody (e : Proof Δ (.eq z t)) (k : Proof Δ (.eq (lhs x) (lhs y)))
    (h : Proof Δ (fact (body z x))) : Proof Δ (fact (body t y)) :=
  change (mapTwo (Library.Partial.Walk.run false)
    (mapOne .rightCode (mapOne .pred e)) k) h

def openEq (w : Term n) (A : F) (e : Proof Δ (.eq (lhs x) k)) :
    Proof Δ (.eq (body (code w (val (form (.exN A)))) x)
      (code (Env.extended true w k) (val (form A)))) := by
  have h := Library.Partial.Walk.codeEq (Δ := Δ) w (.exN A)
  have u := (mapOne .rightCode (mapOne .pred h)).eqTrans
    (tailEq (.numeral 11) (Library.Partial.label w 1 A))
  exact (mapTwo (Library.Partial.Walk.run false) u e).eqTrans
    ((Library.Partial.Walk.openedEq w k A).eqTrans
      (Library.Partial.Walk.codeEq _ _).symmEq)

def introduce {A : F} (e : Proof Δ (.eq (lhs x) k))
    (h : Proof Δ (holds (Env.extended true w k) (val (form A)))) :
    Proof Δ (witnessed w (val (form (.exN A))) x) :=
  change (openEq w A e).symmEq h

def eliminate {A : F} (h : Proof Δ (witnessed w (val (form (.exN A))) x)) :
    Proof Δ (holds (Env.extended true w (lhs x)) (val (form A))) :=
  change (openEq w A (.refl _)) h

def shiftValue (w k : Term n) (a : Num) :
    Proof Δ (.eq (value (Env.extended true w k) (subTerm nextVar a)) (value w a)) :=
  (Library.Eval.frameEq _ _).eqTrans ((Library.Eval.shift w k a).eqTrans
    (Library.Eval.frameEq _ _).symmEq)

def nextValue (w k : Term n) :
    Proof Δ (.eq (value (Env.extended true w k) (.succ (.var 0))) (.unary .succ k)) :=
  (Library.Eval.frameEq _ (.succ (.var 0))).eqTrans (mapOne .succ (Library.Eval.readHead w k))

def addValue (w : Term n) (a b : Num) :
    Proof Δ (.eq (value w (.add a b)) (plus (value w a) (value w b))) :=
  (Library.Eval.frameEq _ (.add a b)).eqTrans (mapTwo .add
    (Library.Eval.frameEq _ a).symmEq (Library.Eval.frameEq _ b).symmEq)

def zeroCase {a : Num} (e : Proof Δ (.eq (value w a) .zero)) :
    Proof Δ (holds w (val (form (.numEq a .zero)))) :=
  equation (e.eqTrans (Library.Eval.frameEq w .zero).symmEq)

def predCase {a : Num} (e : Proof Δ (nonzeroTerm (value w a))) :
    let k := Calc.predValue w (val (num a))
    Proof Δ (witnessed w (val (form (.exN (.numEq (subTerm nextVar a) (.succ (.var 0))))))
      (Calc.witness k)) :=
  introduce (leftField 4 _ _) (equation ((shiftValue _ _ a).eqTrans
    ((Proof.impElim (zeroCases _) e).eqTrans (nextValue _ _).symmEq)))
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
