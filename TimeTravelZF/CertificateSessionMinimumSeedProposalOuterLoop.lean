import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterIndex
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

structure Layout where
  requirement : Formula 1
  width : Term 1
  context : Term 1
  paths : Term 1
  root : Term 1
  node : Term 1
  left : Term 1
  right : Term 1

namespace Layout
open Loop (single pair X I)
variable (B : Layout)

def atInput (z : Term n) (p : Term 1) := p.subst (single z)
def pathsAt (z : Term n) := atInput z B.paths
def rootAt (z : Term n) := atInput z B.root
def rejects (z q : Term n) := miss q (atInput z B.node) (atInput z B.left) (atInput z B.right)
def loop : Loop where
  requirement := B.requirement
  width := B.width
  context := B.context
  count := size B.paths
  conclusion := B.rejects X (arm I (B.pathsAt X) (B.rootAt X))

theorem limit (z : Term n) : B.loop.limit z = size (B.pathsAt z) := by
  simp only [Loop.limit,loop,size,Term.subst_unary]; rfl

theorem input (p : Term 1) (z i : Term n) :
    (atInput X p).subst (pair z i) = atInput z p := by
  rw [atInput,Specialize.termComp,Loop.oneSub]
  rfl

theorem result (z i : Term n) :
    B.loop.result z i = B.rejects z (arm i (B.pathsAt z) (B.rootAt z)) := by
  simp only [Loop.result,loop,rejects,subMiss,subArm,pathsAt,rootAt,input]
  rfl

structure Ready (Γ : List (Formula 2)) where
  ctx : Proof Γ (envOk (B.loop.size X) (B.loop.env X))
  root : Proof Γ (symbolOk (.numeral 3) (B.rootAt X))
  node : Proof Γ (expression (B.loop.size X) (atInput X B.node))
  left : Proof Γ (expression (B.loop.size X) (atInput X B.left))
  right : Proof Γ (expression (B.loop.size X) (atInput X B.right))

def Fits := ∀ {Γ : List (Formula 2)}, Proof Γ (B.loop.needs X) → B.Ready Γ

def Cases (L : HistoryInduction.Language) :=
  HistoryRow L [lower (size (B.pathsAt X)) (.unary .succ I), B.loop.needs X]
    (B.loop.size X) (B.loop.env X)
    (B.rejects X (offer (item I (B.pathsAt X)) (B.rootAt X)))

def first (L : HistoryInduction.Language) (fit : B.Fits) : B.loop.First L := by
  rw [Loop.First,result]
  have h := fit (Γ := [B.loop.needs X]) (.logical (.premise .zero))
  exact ((empty h.ctx h.node h.left h.right).history L).cast
    (move _ _ _ (zero (B.pathsAt X) (B.rootAt X)).symmEq)

def later (fit : B.Fits) (cases : B.Cases L) : B.loop.Later L := by
  rw [Loop.Later,limit,result,result]
  let Γ := [lower (size (B.pathsAt X)) (.unary .succ I), B.loop.needs X]
  have h := fit (Γ := Γ) (.logical (.premise (.succ .zero)))
  have u := SeedSymbols.offer (item I (B.pathsAt X)) h.root
  have v := SeedSymbols.index (stage I (B.pathsAt X)) h.root
  have l := ((rule h.ctx u v h.node h.left h.right).history L).apply cases
  have e := Outer.next (Δ := Γ) (B.rootAt X) (i := I) (t := B.pathsAt X) (.logical (.premise .zero))
  exact l.cast (Template.pairMove 3 (.refl _) (move _ _ _ e.symmEq))

def batch (fit : B.Fits) (cases : B.Cases L) (qf : QuantifierFree B.requirement)
    {f G A : Term 2 → Term 2} (expr : Expressible f)
    (h : ∀ x, Proof hypotheses (B.loop.needs (f x)))
    (hw : ∀ x, Proof hypotheses (.eq (B.loop.size (f x)) w))
    (hg : ∀ x, Proof hypotheses (.eq (B.loop.env (f x)) (G x)))
    (ha : ∀ x, Proof hypotheses (.eq
      (B.rejects (f x) (index (B.pathsAt (f x)) (B.rootAt (f x)))) (A x))) :
    Batch L w G A := by
  refine Loop.batch (B.first L fit) (B.later fit cases) qf expr h hw hg ?_
  intro x
  rw [result,limit]
  exact (move _ _ _ (Outer.last _ _)).eqTrans (ha x)

end Layout
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer