import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterInput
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

namespace Input
variable (B : Input)
structure Good where
  root : Proof hypotheses (symbolOk (.numeral 3) B.root)
  node : Proof hypotheses (expression B.width B.node)
  left : Proof hypotheses (expression B.width B.left)
  right : Proof hypotheses (expression B.width B.right)

def make (h : B.Good) : B.plan.Fits := by
  intro Γ p
  rw [needs] at p
  have u := project h.root X p.conjLeft
  have a := project h.node X p.conjLeft
  have b := project h.left X p.conjLeft
  have c := project h.right X p.conjLeft
  simp only [symbolOk,expression,Formula.subst,Term.subst_binary,Term.subst_one,numberSubst] at u a b c
  constructor <;> (try simp only [sizeAt,stackAt]) <;> (try simp only [Layout.rootAt,plan,atSmall])
  · exact p.conjRight
  · exact u
  · exact a
  · exact b
  · exact c

def active (t : Term 2) (ctx : Proof hypotheses (envOk B.width (B.context.subst (MinimumFold.Pack.bind t)))) :
    Proof hypotheses (B.plan.loop.needs (pack t)) := by
  rw [needs]
  refine .conjIntro ?_ ((mapTwo Context.valid (contextEq _ _) (restore _ _)).eqTrans ctx)
  exact (decode t).symm.formula (A := source) (.eq _ _) (by
    rw [Formula.subst_var]
    exact .logical (.premise .zero))

def denied := miss (index B.paths B.root) B.node B.left B.right

def doneAt (t : Term 2) :
    Proof hypotheses (.eq (B.plan.rejects (pack t)
      (index (B.plan.pathsAt (pack t)) (B.plan.rootAt (pack t)))) B.denied) := by
  simp only [Layout.rejects,Layout.pathsAt,Layout.rootAt,plan,atSmall]
  have e := restore B.denied t
  simp only [denied,subMiss,index,Term.subst_binary] at e
  exact e

def run (h : B.Good) (paths : B.plan.Cases L)
    (ctx : ∀ t, Proof hypotheses (envOk B.width (B.context.subst (MinimumFold.Pack.bind t)))) :
    Batch L B.width (fun t => B.context.subst (MinimumFold.Pack.bind t)) (fun _ => B.denied) := by
  have qf : QuantifierFree B.plan.requirement := .conj (.eq _ _) (.eq _ _)
  refine B.plan.batch (B.make h) paths qf expressible (fun t => B.active t (ctx t)) ?_ ?_ B.doneAt
  · intro t
    rw [sizeAt]
    exact restore _ _
  · intro t
    rw [stackAt]
    exact contextEq _ _

end Input
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer