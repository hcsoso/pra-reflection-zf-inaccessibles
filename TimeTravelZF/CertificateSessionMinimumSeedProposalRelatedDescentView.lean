import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentMatrix
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
def atZero (e : Proof Δ (.eq i .zero)) (d x : Term n) :
    Proof Δ (.eq (Descend.view i d x) (.binary AuxCode.matrix d x)) :=
  Driver.chooseZero e _ _
def atLive (e : Proof Δ (nonzeroTerm i)) (d x : Term n) :
    Proof Δ (.eq (Descend.view i d x) (.binary AuxCode.signed x .zero)) :=
  Driver.chooseLive e _ _

def viewNeg (i : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) :
    Proof Δ (.eq (Descend.view i (widthAt s) (TupleCode.first s))
      (deny (Descend.view i (widthAt s) (arg s)))) := by
  have l := (mapTwo AuxCode.matrix (.refl (widthAt s)) (shapeAt h t)).eqTrans (matrixNeg (negativeOk h t))
  have r := (mapTwo AuxCode.signed (shapeAt h t) (.refl .zero)).eqTrans (Arity.negative _)
  refine Orient.split (.eq i .zero) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    exact (atZero e _ _).eqTrans ((PRA.under _ l).eqTrans (mapTwo .nodeCode (.refl _) (atZero e _ _).symmEq))
  · have e : Proof (nonzeroTerm i :: Δ) (nonzeroTerm i) := .logical (.premise .zero)
    exact (atLive e _ _).eqTrans ((PRA.under _ r).eqTrans (mapTwo .nodeCode (.refl _) (atLive e _ _).symmEq))

def viewJoin (i : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (.eq (Descend.view i (widthAt s) (TupleCode.first s))
      (targetJoin (Descend.view i (widthAt s) (Descend.lhs s))
        (Descend.view i (widthAt s) (Descend.rhs s)))) := by
  have a := pairOk h t
  have l := (mapTwo AuxCode.matrix (.refl (widthAt s)) (bothAt h t)).eqTrans (matrixJoin a.conjLeft a.conjRight)
  have r := (mapTwo AuxCode.signed (bothAt h t) (.refl .zero)).eqTrans (Arity.both _ _)
  refine Orient.split (.eq i .zero) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    exact (atZero e _ _).eqTrans ((PRA.under _ l).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (atZero e _ _).symmEq (atZero e _ _).symmEq)))
  · have e : Proof (nonzeroTerm i :: Δ) (nonzeroTerm i) := .logical (.premise .zero)
    exact (atLive e _ _).eqTrans ((PRA.under _ r).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (atLive e _ _).symmEq (atLive e _ _).symmEq)))

def enterFrame (i : Term n) (h : Proof Δ (dataAt k x g (Descend.view i k x) (Descend.view (flip i) k x))) :
    Proof Δ (data (Descend.frame x i k g)) := by
  have e : Proof Δ (.eq (Descend.frame x i k g) (cons x (cons i (cons k g)))) := .refl _
  have r := headEq (restEq e)
  have b := headEq (restEq (restEq e))
  exact dataMap (headEq e) b (restEq (restEq (restEq e))) (viewMap r b (headEq e))
    (viewMap (mapThree .ifZero r (.refl _) (.refl _)) b (headEq e)) h

def negData (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) : Proof Δ (data (nextNeg s)) := by
  have ok := negativeOk h t
  have p := prepend _ (viewFixed (Descend.reverseFlag s) ok) h.conjRight.conjLeft
  have e := (flipTwice (flag s) (widthAt s) (arg s) (Δ := Δ))
  have u := (mapTwo .nodeCode (.refl (.numeral 8)) e).eqTrans (viewNeg (flag s) h t).symmEq
  exact enterFrame _ (.conjIntro ok (.conjIntro p (.conjIntro (presentHead _ _)
    (presentTail _ (memTransport (.refl _) u h.conjRight.conjRight.conjLeft)))))

def expanded (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (parameters (widthAt s) (Descend.expanded s)) :=
  prepend _ (viewFixed (flag s) (pairOk h t).conjLeft)
    (prepend _ (viewFixed (flag s) (pairOk h t).conjRight) h.conjRight.conjLeft)

def conjunct (p : Proof Δ (parameters (widthAt s) (Descend.expanded s)))
    (ok : Proof Δ (Uniform.admissible (widthAt s) x))
    (yes : Proof Δ (present (Descend.expanded s) (pos s x))) :
    Proof Δ (data (nextConj s x)) :=
  enterFrame _ (.conjIntro ok (.conjIntro
    (prepend _ (NumberLift.neg (viewFixed (Descend.reverseFlag s) ok)) p)
    (.conjIntro (presentTail _ yes) (presentHead _ _))))

def bothData (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (.conj (data (nextConj s (Descend.lhs s))) (data (nextConj s (Descend.rhs s)))) :=
  .conjIntro (conjunct (expanded h t) (pairOk h t).conjLeft (presentHead _ _))
    (conjunct (expanded h t) (pairOk h t).conjRight (presentTail _ (presentHead _ _)))
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer