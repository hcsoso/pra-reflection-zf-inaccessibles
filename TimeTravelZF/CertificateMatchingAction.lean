import TimeTravelZF.CertificateInertSyntax
import TimeTravelZF.CertificateMatchingRead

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


open Walk (Action)
open AnswerCode.Route.Service (fixedNumeral upAction)

def moveFormula (r : Action n) (d : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (r.form d a) (r.form d b)) := by
  cases r with
  | shift => exact mapTwo Shift.form h (.refl _)
  | inst t => exact mapThree (Substitution.scanWith Substitution.formulaStep) h (.refl _) (.refl t)

def actLookup (r : Action n) (d i x : Term n) :
    Proof Δ (.eq (r.term d (lookup i x)) (lookup i (r.term d x))) := by
  let e := Term.unary Target.numerals i
  have tail := (r.link (Δ := Δ) d e .zero).eqTrans
    (mapTwo .nodeCode (fixedNumeral r d i) (r.empty d))
  exact Template.Root.app r _ _ ((r.link d x (cons e .zero)).eqTrans
    (mapTwo .nodeCode (.refl _) tail))

def actEntry (r : Action n) (d i x y : Term n) :
    Proof Δ (.eq (r.form d (entry i x y)) (entry i (r.term d x) (r.term d y))) := by
  refine (r.atom _ _ _).eqTrans (Template.pairMove 1 (actLookup r d i x) ?_)
  cases r with
  | shift => exact Path.componentShift i (.refl _)
  | inst t => exact Path.componentInst i (.refl _)

def moved (r : Action n) (d x y i : Term n) :=
  Formula.eq (r.form d (linksAt x y i)) (linksAt (r.term d x) (r.term d y) i)

def initialMove (r : Action n) (d x y : Term n) : Proof Δ (moved r d x y .zero) :=
  (moveFormula r d (empty x y)).eqTrans
    ((Inert.fixedForm r (baseOk d)).eqTrans (empty _ _).symmEq)

def advanceMove (r : Action n) (d x y i : Term n) :
    Proof Δ (.imp (moved r d x y i) (moved r d x y (.unary .succ i))) := by
  refine .impIntro ((moveFormula r d (unfoldLinks i x y)).eqTrans ?_)
  exact (r.connective 1 (by decide) (by decide) d _ _).eqTrans
    ((Template.pairMove 2 (actEntry r d i x y) (.logical (.premise .zero))).eqTrans
      (unfoldLinks _ _ _).symmEq)

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode