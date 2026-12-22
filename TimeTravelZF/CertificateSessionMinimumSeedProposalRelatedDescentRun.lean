import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentTick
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

def visit (D : Driver) (p d s k : Term n) :=
  Formula.conj (D.sound p k)
    (.conj (.eq s (want (D.stack p k)))
      (.conj (D.active (fst p) s)
        (Internal.lower d (.binary .add (D.pay s) (owed (D.stack p k))))))
def done (D : Driver) (p d v k : Term n) :=
  Formula.conj (D.sound p k)
    (.conj (D.valid (fst p) (want (D.stack p k)) v)
      (Internal.lower d (owed (D.stack p k))))

def running (D : Driver) (p d x : Term n) :=
  let s := TupleCode.first (rest x)
  let k := rest (rest x)
  let A := Formula.eq (TupleCode.first x) .zero
  Formula.conj (.imp A (.conj (.eq x (Traversal.push s k)) (D.visit p d s k)))
    (.imp A.neg (.conj (.eq x (Traversal.pop s k)) (D.done p d s k)))

def stackMap (e : Proof Δ (.eq k l)) (D : Driver) (p : Term n) :
    Proof Δ (.eq (D.stack p k) (D.stack p l)) := mapTwo _ e (.refl _)
def soundMap (e : Proof Δ (.eq k l)) (u : Proof Δ (D.sound p l)) : Proof Δ (D.sound p k) :=
  (mapOne .leftCode (stackMap e D p)).eqTrans u
def owedMap (e : Proof Δ (.eq k l)) (D : Driver) (p : Term n) :
    Proof Δ (.eq (owed (D.stack p k)) (owed (D.stack p l))) :=
  mapOne .rightCode (mapOne .rightCode (stackMap e D p))
def wantMap (e : Proof Δ (.eq k l)) (D : Driver) (p : Term n) :
    Proof Δ (.eq (want (D.stack p k)) (want (D.stack p l))) :=
  mapOne .leftCode (mapOne .rightCode (stackMap e D p))
def visitMap (e : Proof Δ (.eq s x)) (b : Proof Δ (.eq k l)) (u : Proof Δ (D.visit p d x l)) :
    Proof Δ (D.visit p d s k) :=
  .conjIntro (soundMap b u.conjLeft)
    (.conjIntro (e.eqTrans (u.conjRight.conjLeft.eqTrans (wantMap b D p).symmEq))
      (.conjIntro (activeMap e u.conjRight.conjRight.conjLeft)
        (replaceBound (.refl _) (mapTwo .add (mapOne Traversal.count (mapOne D.rank e))
          (owedMap b D p)).symmEq u.conjRight.conjRight.conjRight)))
def doneMap (e : Proof Δ (.eq s x)) (b : Proof Δ (.eq k l)) (u : Proof Δ (D.done p d x l)) :
    Proof Δ (D.done p d s k) :=
  .conjIntro (soundMap b u.conjLeft) (.conjIntro (validMap (wantMap b D p) e u.conjRight.conjLeft)
    (replaceBound (.refl _) (owedMap b D p).symmEq u.conjRight.conjRight))

def visiting (e : Proof Δ (.eq x (Traversal.push s k))) (u : Proof Δ (D.visit p d s k)) :
    Proof Δ (D.running p d x) := by
  have b := restEq (Δ := Δ) (a := .zero) (b := cons s k) e
  have i := headEq b
  have j := restEq b
  have v := visitMap i j u
  have m := e.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode i.symmEq j.symmEq))
  exact .conjIntro (.impIntro (PRA.under _ (.conjIntro m v)))
    (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ (headEq e)))))

def returning (e : Proof Δ (.eq x (Traversal.pop v k))) (u : Proof Δ (D.done p d v k)) :
    Proof Δ (D.running p d x) := by
  have b := restEq (Δ := Δ) (a := .one) (b := cons v k) e
  have i := headEq b
  have j := restEq b
  have a := doneMap i j u
  have m := e.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode i.symmEq j.symmEq))
  have h : Proof Δ (nonzeroTerm (TupleCode.first x)) := liveEq (headEq e).symmEq (.succNotZero _)
  exact .conjIntro (.impIntro (.absurd (.impElim (PRA.under _ h) (.logical (.premise .zero)))))
    (.impIntro (PRA.under _ (.conjIntro m a)))

def spend (h : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (Internal.lower (.unary .pred d) i) := by
  have e := ((succAdd i _).symmEq.eqTrans h)
  exact withinOf ((predSucc _).symmEq.eqTrans (mapOne .pred e))

def extendCost (h : Proof Δ (Internal.lower x y)) (a : Term n) :
    Proof Δ (Internal.lower (.binary .add x a) (.binary .add y a)) :=
  withinOf ((swapLast _ _ _).eqTrans (mapTwo .add h (.refl _)))

def spendPlus (h : Proof Δ (Internal.lower d (.binary .add x a)))
    (e : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (Internal.lower (.unary .pred d) (.binary .add y a)) :=
  spend (extendBound h (replaceBound (.refl _) (succAdd _ _) (extendCost e a)))

end Driver
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer