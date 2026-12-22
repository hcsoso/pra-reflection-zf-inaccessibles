import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentStack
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

def chooseZero (e : Proof Δ (.eq a .zero)) (x y : Term n) :
    Proof Δ (.eq (Traversal.choose a x y) x) :=
  (mapThree .ifZero e (.refl x) (.refl y)).eqTrans (zeroBranch _ _)

def chooseLive (e : Proof Δ (nonzeroTerm a)) (x y : Term n) :
    Proof Δ (.eq (Traversal.choose a x y) y) :=
  (mapThree .ifZero ((PairRange.nonempty e).symmEq.eqTrans (nodeEq _ _))
    (.refl x) (.refl y)).eqTrans (succBranch _ _ _)

def firstAt (e : Proof Δ (.eq x (pair a b))) : Proof Δ (.eq (fst x) a) :=
  (mapOne .leftCode e).eqTrans (pairFields.left _ _)
def secondAt (e : Proof Δ (.eq x (pair a b))) : Proof Δ (.eq (snd x) b) :=
  (mapOne .rightCode e).eqTrans (pairFields.right _ _)

def getWant (e : Proof Δ (.eq x (state a b d))) : Proof Δ (.eq (want x) b) :=
  firstAt (secondAt e)
def getOwed (e : Proof Δ (.eq x (state a b d))) : Proof Δ (.eq (owed x) d) :=
  secondAt (secondAt e)

def frame (D : Driver) (p k s a : Term n) :=
  Formula.conj (D.sound p k)
    (.conj (.eq s (want (D.stack p k)))
      (.conj (D.active (fst p) s)
        (.conj (nonzeroTerm (D.degree s))
          (.imp (nonzeroTerm a) (.conj (nonzeroTerm (.unary .pred (D.degree s)))
            (D.valid (fst p) (D.left s) (.unary .pred a)))))))

def activeMap (e : Proof Δ (.eq x y)) (h : Proof Δ (D.active z y)) :
    Proof Δ (D.active z x) :=
  (mapTwo D.legal (.refl z) e).eqTrans h
def validMap (e : Proof Δ (.eq x y)) (v : Proof Δ (.eq a b)) (h : Proof Δ (D.valid z y b)) :
    Proof Δ (D.valid z x a) :=
  (mapThree D.result (.refl z) e v).eqTrans h

def addSound (h : Proof Δ (D.frame p k s a)) :
    Proof Δ (D.sound p (cons (cons s a) k)) := by
  have es := headEq (Δ := Δ) (.refl (cons s a))
  have ea := restEq (Δ := Δ) (.refl (cons s a))
  have g := h.conjRight.conjRight
  have ed := mapOne D.f.degree es
  refine (firstAt (D.pushed p (cons s a) k)).eqTrans (D.markIn ?_)
  refine .conjIntro h.conjLeft (.conjIntro (es.eqTrans h.conjRight.conjLeft)
    (.conjIntro (activeMap es g.conjLeft) (.conjIntro (liveEq ed.symmEq g.conjRight.conjLeft)
      (.impIntro ?_))))
  let A := nonzeroTerm (rest (cons s a))
  have u := (PRA.under A g.conjRight.conjRight).impElim
    (liveEq (PRA.under A ea) (.logical (.premise .zero)))
  exact .conjIntro (liveEq (mapOne .pred (PRA.under A ed.symmEq)) u.conjLeft)
    (validMap (mapOne D.f.left (PRA.under A es)) (mapOne .pred (PRA.under A ea)) u.conjRight)

def peel (h₁ : Proof Δ (D.sound p (cons h k))) :
    Proof Δ (D.frame p k (TupleCode.first h) (rest h)) :=
  D.markOut ((firstAt (D.pushed p h k)).symmEq.eqTrans h₁)

def addWant (D : Driver) (p k s a : Term n) :
    Proof Δ (.eq (want (D.stack p (cons (cons s a) k))) (D.child s a)) := by
  have es := headEq (Δ := Δ) (.refl (cons s a))
  have ea := restEq (Δ := Δ) (.refl (cons s a))
  exact (getWant (D.pushed p (cons s a) k)).eqTrans
    (mapThree .ifZero ea (mapOne D.f.left es) (mapOne D.f.right es))

def addOwed (D : Driver) (p k s a : Term n) :
    Proof Δ (.eq (owed (D.stack p (cons (cons s a) k)))
      (.binary .add (D.fee s a) (owed (D.stack p k)))) := by
  have es := headEq (Δ := Δ) (.refl (cons s a))
  have ea := restEq (Δ := Δ) (.refl (cons s a))
  have f := mapThree .ifZero ea
    (mapThree .ifZero (mapOne .pred (mapOne D.f.degree es)) (.refl .one)
      (mapOne .succ (mapOne .succ (mapOne Traversal.count
        (mapOne D.rank (mapOne D.f.right es)))))) (.refl .one)
  exact (getOwed (D.pushed p (cons s a) k)).eqTrans (mapTwo .add f (.refl _))
end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer