import TimeTravelZF.CertificateEvidenceAtoms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


open Walk (Action raised raisedZero substVar)
open ClaimCode
open ClaimCode.Matching (numbers linksAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open Maximal (existsCode)
variable {z i : Term n}

open ClaimCode.Path.ArithmeticRead (direct)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)
open SourceProgram (value)

def compareEq (ht : Proof Δ (expression w t)) (hz : Proof Δ (expression w z))
    (y a : Term n) :
    Proof Δ (.eq (Assembly.conj (atField t z y (compat a))
      (atField t z y (Service.agrees a))) (agreesAt t z (value a))) := by
  have u := readBindings (Δ := Δ) false (t := t) (z := fun d => raised d t)
    (fun _ => .refl _) a ClaimCode.shape
  have v := readBindings (Δ := Δ) false (t := t) (z := fun d => raised d t)
    (fun _ => .refl _) a ClaimCode.agrees
  refine pairMove 2 ((moveBoth z y u).eqTrans ?_) ((moveBoth z y v).eqTrans ?_)
  · refine (pairAtBoth _ _ _ _).eqTrans ?_
    exact pairMove 2 (atomAt ht hz y a _ _) (atomAt ht hz y a _ _)
  · exact atomAt ht hz y a _ _

def bundle (t z y a : Term n) :=
  Assembly.conj (atField t z y (compat a))
    (Assembly.conj (atField t z y (Service.agrees a))
      (Assembly.conj (linksAt (numbers z) y (.unary Uniform.arityP a)) (Assembly.neg (truth a y))))

def bundleEq (hz : Proof Δ (expression w z)) (t y a : Term n) :
    Proof Δ (.eq (bothAt z y (evidence false t a)) (bundle t z y a)) :=
  (pairAtBoth _ _ _ _).eqTrans (pairMove 2 (.refl _)
    ((pairAtBoth _ _ _ _).eqTrans (pairMove 2 (.refl _)
      ((pairAtBoth _ _ _ _).eqTrans (pairMove 2 (testsEq hz t y a) (denialEq t z y a))))))

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
