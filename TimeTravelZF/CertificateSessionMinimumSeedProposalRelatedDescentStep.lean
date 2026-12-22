import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentReturn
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


namespace Driver
variable {D : Driver}
open Sequence (headEq restEq)

def popStep (C : D.Protocol) (ex : Proof Δ (.eq x (Traversal.pop v k))) (u : Proof Δ (D.done p d v k)) :
    Proof Δ (D.running p (.unary .pred d) (.unary D.f.step x)) := by
  refine Orient.split (.eq k .zero) ?_ ?_
  · let A := Formula.eq k .zero
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    have a := doneMap (.refl _) h.symmEq (PRA.under A u)
    have e := (PRA.under A ex).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) h))
    refine returning ((mapOne D.f.step e).eqTrans (pad _ _)) (.conjIntro a.conjLeft
      (.conjIntro a.conjRight.conjLeft ?_))
    exact replaceBound (.refl _) (getOwed (D.empty p)).symmEq (withinOf (zeroAdd _))
  · let A := nonzeroTerm k
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    have b := PairRange.nonempty h
    have a := doneMap (.refl _) b (PRA.under A u)
    have e := (PRA.under A ex).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) b.symmEq))
    have q := D.pushed (Δ := A :: Δ) p (.unary .leftCode (.unary .pred k)) (.unary .rightCode (.unary .pred k))
    exact workStep C ((mapOne D.f.step e).eqTrans (tickFrame D.f v (.unary .leftCode (.unary .pred k)) (.unary .rightCode (.unary .pred k))))
      (.conjIntro (peel a.conjLeft) (.conjIntro
        (validMap (getWant q).symmEq (.refl _) a.conjRight.conjLeft)
        (replaceBound (.refl _) (getOwed q) a.conjRight.conjRight)))

def advance (C : D.Protocol) (h : Proof Δ (D.running p d x)) :
    Proof Δ (D.running p (.unary .pred d) (.unary D.f.step x)) := by
  let A := Formula.eq (TupleCode.first x) .zero
  refine Orient.split A ?_ ?_
  · have a := (PRA.under A h.conjLeft).impElim (.logical (.premise .zero))
    exact visitStep C a.conjLeft a.conjRight
  · have b := (PRA.under A.neg h.conjRight).impElim (.logical (.premise .zero))
    exact popStep C b.conjLeft b.conjRight

def noFee (e : Proof Δ (Internal.lower .zero (.binary .add .one k))) : Proof Δ .falsum :=
  (.succNotZero _ : Proof Δ (nonzeroTerm (.unary .succ (.binary .add .zero k)))).impElim
    ((succAdd .zero k).symmEq.eqTrans (withinZero e))

def impossible (u : Proof Δ (D.work p .zero k s a v)) : Proof Δ .falsum := by
  have g := u.conjRight.conjRight
  suffices f : Proof Δ (Internal.lower (D.fee s a) .one) from
    noFee (extendBound g (extendCost f _))
  refine Orient.split (.eq a .zero) ?_ ?_
  · let A := Formula.eq a .zero
    have e : Proof (A :: Δ) A := .logical (.premise .zero)
    let B := Formula.eq (.unary .pred (D.degree s)) .zero
    refine Orient.split B ?_ ?_
    · have j : Proof (B :: A :: Δ) B := .logical (.premise .zero)
      exact replaceBound ((chooseZero (PRA.under B e) _ _).eqTrans (chooseZero j _ _)).symmEq
        (.refl _) (withinSelf _)
    · have j : Proof (B.neg :: A :: Δ) B.neg := .logical (.premise .zero)
      exact replaceBound ((chooseZero (PRA.under B.neg e) _ _).eqTrans (chooseLive j _ _)).symmEq
        (.refl _) (withinOf ((succAdd .zero _).eqTrans (mapOne .succ (zeroAdd _))))
  · have e : Proof (nonzeroTerm a :: Δ) (nonzeroTerm a) := .logical (.premise .zero)
    exact replaceBound (chooseLive e _ _).symmEq (.refl _) (withinSelf _)

def doneAtZero (u : Proof Δ (D.done p .zero v k)) : Proof Δ (D.valid (fst p) (snd p) v) := by
  refine Orient.split (.eq k .zero) ?_ ?_
  · let A := Formula.eq k .zero
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    have a := doneMap (.refl _) h.symmEq (PRA.under A u)
    exact validMap (getWant (D.empty p)).symmEq (.refl _) a.conjRight.conjLeft
  · let A := nonzeroTerm k
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    have a := doneMap (.refl _) (PairRange.nonempty h) (PRA.under A u)
    have q := D.pushed (Δ := A :: Δ) p (.unary .leftCode (.unary .pred k)) (.unary .rightCode (.unary .pred k))
    exact .absurd (impossible (.conjIntro (peel a.conjLeft) (.conjIntro
      (validMap (getWant q).symmEq (.refl _) a.conjRight.conjLeft)
      (replaceBound (.refl _) (getOwed q) a.conjRight.conjRight))))

def complete (C : D.Protocol) (h : Proof Δ (D.running p .zero x)) :
    Proof Δ (D.valid (fst p) (snd p) (TupleCode.first (rest x))) := by
  let A := Formula.eq (TupleCode.first x) .zero
  refine Orient.split A ?_ ?_
  · have a := (PRA.under A h.conjLeft).impElim (.logical (.premise .zero))
    exact .absurd (noFee (extendBound a.conjRight.conjRight.conjRight.conjRight
      (extendCost (C.positive _) _)))
  · have b := (PRA.under A.neg h.conjRight).impElim (.logical (.premise .zero))
    exact doneAtZero b.conjRight
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer