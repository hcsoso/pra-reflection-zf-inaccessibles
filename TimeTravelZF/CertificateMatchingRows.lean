import TimeTravelZF.CertificateMatchingLaws

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan
open Path.ArithmeticRead (directValid)
open Path (fromEnv packed component componentOk)
open AnswerCode.Route.Service (numeralStep)
variable {t z f : Term n}

def headRow (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (ha : Proof Δ (expression w a)) (hz : Proof Δ (expression w z))
    (e : Row Δ w g (equals z a)) :
    Row Δ w g (equals (lookup .zero (numbers (extend f a))) z) := by
  have v : ∀ j, Proof Δ (expression w (headArgs f a z j)) :=
    fun j => Fin.cases hf (Fin.cases ha (Fin.cases hz (fun k => Fin.elim0 k))) j
  have h := Template.Standard.applyFixed (directValid v) (fromEnv ctx) headLaw
  let u := numbers (extend f a)
  have c := Template.pairMove 1 (changeIndex u ((numeralBase (Δ := Δ)).eqTrans
    (Template.Standard.zero (Path.ArithmeticRead.direct (headArgs f a z))).symmEq)) (.refl z)
  have ok := Translation.moveWell c.symmEq (equalsOk (lookupOk .zero (extendedOk hf ha)) hz)
  exact (Row.cast (a := equals (TupleSyntax.bin (program getDefault) u (Pattern.expr (headArgs f a z) .zero)) z)
    ⟨_,applyRow ctx ok h.check e.check⟩ c.symmEq)

def tailRow (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (ha : Proof Δ (expression w a))
    (ht : Proof Δ (expression w t)) (hz : Proof Δ (expression w z))
    (h : Row Δ w g (equals (lookup i (numbers f)) t)) (e : Row Δ w g (equals z t)) :
    Row Δ w g (equals (lookup (.unary .succ i) (numbers (extend f a))) z) := by
  have v : ∀ j, Proof Δ (expression w (tailArgs f a i t z j)) :=
    fun j => Fin.cases hf (Fin.cases ha (Fin.cases (numeralOk w i)
      (Fin.cases ht (Fin.cases hz (fun k => Fin.elim0 k))))) j
  have r := Template.Standard.applyFixed (directValid v) (fromEnv ctx) tailLaw
  let u := numbers (extend f a)
  have c := Template.pairMove 1 (changeIndex u (numeralStep (Δ := Δ) i)) (.refl z)
  have ok := Translation.moveWell c.symmEq (equalsOk (lookupOk (.unary .succ i) (extendedOk hf ha)) hz)
  have mid := arrowOk (equalsOk hz ht) ok
  exact Row.cast ⟨_,applyRow ctx ok (applyRow ctx mid r.check h.check) e.check⟩ c.symmEq

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode