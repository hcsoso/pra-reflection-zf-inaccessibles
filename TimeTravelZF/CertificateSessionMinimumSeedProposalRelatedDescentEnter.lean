import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentRun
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

structure Protocol (D : Driver) where
  positive {n : Nat} {Δ : List (Formula n)} (s : Term n) :
    Proof Δ (Internal.lower (D.pay s) .one)
  leaf {n : Nat} {Δ : List (Formula n)} {z s : Term n} :
    Proof Δ (D.active z s) → Proof Δ (.eq (D.degree s) .zero) →
    Proof Δ (D.valid z s (D.f.instruction s .zero .zero))
  enter {n : Nat} {Δ : List (Formula n)} {z s : Term n} :
    Proof Δ (D.active z s) → Proof Δ (nonzeroTerm (D.degree s)) →
    Proof Δ (.conj (D.active z (D.left s))
      (Internal.lower (D.pay s) (.unary .succ (.binary .add (D.pay (D.left s)) (D.fee s .zero)))))
  unary {n : Nat} {Δ : List (Formula n)} {z s v : Term n} :
    Proof Δ (D.active z s) → Proof Δ (nonzeroTerm (D.degree s)) →
    Proof Δ (.eq (.unary .pred (D.degree s)) .zero) → Proof Δ (D.valid z (D.left s) v) →
    Proof Δ (D.valid z s (D.f.instruction s v .zero))
  other {n : Nat} {Δ : List (Formula n)} {z s : Term n} :
    Proof Δ (D.active z s) → Proof Δ (nonzeroTerm (D.degree s)) →
    Proof Δ (nonzeroTerm (.unary .pred (D.degree s))) → Proof Δ (D.active z (D.right s))
  binary {n : Nat} {Δ : List (Formula n)} {z s v w : Term n} :
    Proof Δ (D.active z s) → Proof Δ (nonzeroTerm (D.degree s)) →
    Proof Δ (nonzeroTerm (.unary .pred (D.degree s))) → Proof Δ (D.valid z (D.left s) v) →
    Proof Δ (D.valid z (D.right s) w) → Proof Δ (D.valid z s (D.f.instruction s v w))

variable (C : D.Protocol)
def atomic (C : D.Protocol) (u : Proof Δ (D.visit p d s k))
    (e : Proof Δ (.eq (D.degree s) .zero)) :
    Proof Δ (D.done p (.unary .pred d) (D.f.instruction s .zero .zero) k) := by
  have h := u.conjRight.conjRight
  have b := spendPlus h.conjRight (C.positive s)
  exact .conjIntro u.conjLeft
    (.conjIntro (validMap u.conjRight.conjLeft.symmEq (.refl _) (C.leaf h.conjLeft e))
      (replaceBound (.refl _) (zeroAdd _) b))

def descend (C : D.Protocol) (u : Proof Δ (D.visit p d s k))
    (e : Proof Δ (nonzeroTerm (D.degree s))) :
    Proof Δ (D.visit p (.unary .pred d) (D.left s) (cons (cons s .zero) k)) := by
  have h := u.conjRight.conjRight
  have f : Proof Δ (D.frame p k s .zero) :=
    .conjIntro u.conjLeft (.conjIntro u.conjRight.conjLeft (.conjIntro h.conjLeft
      (.conjIntro e (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl _)))))))
  have l := C.enter h.conjLeft e
  have w := (D.addWant (Δ := Δ) p k s .zero).eqTrans (chooseZero (.refl _) _ _)
  have b := spendPlus h.conjRight l.conjRight
  have m := (addAssoc (Δ := Δ) (D.pay (D.left s)) (D.fee s .zero) (owed (D.stack p k))).eqTrans
    (mapTwo .add (.refl _) (D.addOwed p k s .zero).symmEq)
  exact .conjIntro (addSound f) (.conjIntro w.symmEq
    (.conjIntro l.conjLeft (replaceBound (.refl _) m b)))

def visitStep (C : D.Protocol) (ex : Proof Δ (.eq x (Traversal.push s k))) (u : Proof Δ (D.visit p d s k)) :
    Proof Δ (D.running p (.unary .pred d) (.unary D.f.step x)) := by
  have q := (mapOne D.f.step ex).eqTrans (tickVisit D.f s k)
  refine Orient.split (.eq (D.degree s) .zero) ?_ ?_
  · let A := Formula.eq (D.degree s) .zero
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    exact returning ((PRA.under A q).eqTrans (chooseZero h _ _)) (atomic C (PRA.under A u) h)
  · let A := nonzeroTerm (D.degree s)
    have h : Proof (A :: Δ) A := .logical (.premise .zero)
    exact visiting ((PRA.under A q).eqTrans (chooseLive h _ _)) (descend C (PRA.under A u) h)

end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer