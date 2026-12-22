import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentEnter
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

def finishCost (h : Proof Δ (Internal.lower d (.binary .add .one a))) :
    Proof Δ (Internal.lower (.unary .pred d) a) :=
  replaceBound (.refl _) (zeroAdd _) (spendPlus h (withinSelf .one))

def work (D : Driver) (p d k s a v : Term n) :=
  Formula.conj (D.frame p k s a) (.conj (D.valid (fst p) (D.child s a) v)
    (Internal.lower d (.binary .add (D.fee s a) (owed (D.stack p k)))))

def afterUnary (C : D.Protocol) (u : Proof Δ (D.work p d k s a v))
    (ea : Proof Δ (.eq a .zero)) (e : Proof Δ (.eq (.unary .pred (D.degree s)) .zero)) :
    Proof Δ (D.done p (.unary .pred d) (D.f.instruction s v .zero) k) := by
  have h := u.conjLeft.conjRight.conjRight
  have y := validMap (chooseZero ea (D.left s) (D.right s)).symmEq (.refl _) u.conjRight.conjLeft
  have l := C.unary h.conjLeft h.conjRight.conjLeft e y
  have f : Proof Δ (.eq (D.fee s a) .one) :=
    (chooseZero ea _ _).eqTrans (chooseZero e _ _)
  exact .conjIntro u.conjLeft.conjLeft
    (.conjIntro (validMap u.conjLeft.conjRight.conjLeft.symmEq (.refl _) l)
      (finishCost (replaceBound (.refl _) (mapTwo .add f (.refl _)) u.conjRight.conjRight)))

def afterRight (C : D.Protocol) (u : Proof Δ (D.work p d k s a v))
    (ea : Proof Δ (nonzeroTerm a)) :
    Proof Δ (D.done p (.unary .pred d) (D.f.instruction s (.unary .pred a) v) k) := by
  have h := u.conjLeft.conjRight.conjRight
  have w := h.conjRight.conjRight.impElim ea
  have y := validMap (chooseLive ea (D.left s) (D.right s)).symmEq (.refl _) u.conjRight.conjLeft
  have l := C.binary h.conjLeft h.conjRight.conjLeft w.conjLeft w.conjRight y
  have f : Proof Δ (.eq (D.fee s a) .one) := chooseLive ea _ _
  exact .conjIntro u.conjLeft.conjLeft
    (.conjIntro (validMap u.conjLeft.conjRight.conjLeft.symmEq (.refl _) l)
      (finishCost (replaceBound (.refl _) (mapTwo .add f (.refl _)) u.conjRight.conjRight)))

def afterLeft (C : D.Protocol) (u : Proof Δ (D.work p d k s a v))
    (ea : Proof Δ (.eq a .zero)) (e : Proof Δ (nonzeroTerm (.unary .pred (D.degree s)))) :
    Proof Δ (D.visit p (.unary .pred d) (D.right s) (cons (cons s (.unary .succ v)) k)) := by
  have h := u.conjLeft.conjRight.conjRight
  have y := validMap (chooseZero ea (D.left s) (D.right s)).symmEq (.refl _) u.conjRight.conjLeft
  have l := C.other h.conjLeft h.conjRight.conjLeft e
  let r := D.pay (D.right s)
  have f : Proof Δ (.eq (D.fee s a) (.unary .succ (.binary .add r (D.fee s (.unary .succ v))))) :=
    (chooseZero ea _ _).eqTrans ((chooseLive e _ _).eqTrans
      (mapOne .succ ((mapTwo .add (.refl r) (succBranch v _ _)).eqTrans
        ((addSucc r .zero).eqTrans (mapOne .succ (addZero _)))).symmEq))
  have b := spendPlus u.conjRight.conjRight (withinOf ((addZero _).eqTrans f.symmEq))
  have m := (addAssoc (Δ := Δ) r (D.fee s (.unary .succ v)) (owed (D.stack p k))).eqTrans
    (mapTwo .add (.refl _) (D.addOwed p k s (.unary .succ v)).symmEq)
  have w := (D.addWant (Δ := Δ) p k s (.unary .succ v)).eqTrans (succBranch v _ _)
  refine .conjIntro (addSound ?_) (.conjIntro w.symmEq
    (.conjIntro l (replaceBound (.refl _) m b)))
  exact .conjIntro u.conjLeft.conjLeft (.conjIntro u.conjLeft.conjRight.conjLeft
    (.conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft
      (.impIntro (PRA.under _ (.conjIntro e (validMap (.refl _) (predSucc _) y)))))))

def workStep (C : D.Protocol) (ex : Proof Δ (.eq x (again D.f v s a k)))
    (u : Proof Δ (D.work p d k s a v)) :
    Proof Δ (D.running p (.unary .pred d) x) := by
  refine Orient.split (.eq a .zero) ?_ ?_
  · let A := Formula.eq a .zero
    let B := Formula.eq (.unary .pred (D.degree s)) .zero
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    have r := (PRA.under A ex).eqTrans (chooseZero h _ _)
    refine Orient.split B ?_ ?_
    · have j : Proof (B :: A :: Δ) B := .logical (.premise .zero)
      exact returning ((PRA.under B r).eqTrans (chooseZero j _ _))
        (afterUnary C (PRA.under B (PRA.under A u)) (PRA.under B h) j)
    · have j : Proof (B.neg :: A :: Δ) B.neg := .logical (.premise .zero)
      exact visiting ((PRA.under B.neg r).eqTrans (chooseLive j _ _))
        (afterLeft C (PRA.under B.neg (PRA.under A u)) (PRA.under B.neg h) j)
  · let A := nonzeroTerm a
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    exact returning ((PRA.under A ex).eqTrans (chooseLive h _ _)) (afterRight C (PRA.under A u) h)
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer