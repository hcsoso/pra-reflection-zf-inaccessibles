import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterTransfer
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

structure Input where
  width : Term 2
  context : Term 3
  paths : Term 2
  root : Term 2
  node : Term 2
  left : Term 2
  right : Term 2

namespace Input

def small (p : Term n) := slots (fst (fst p)) (snd (fst p))
def large (p : Term n) : Fin 3 → Term n :=
  Fin.cases (small p 0) (Fin.cases (small p 1) (Fin.cases (snd p) Fin.elim0))
def pack (t : Term 2) := pair (pair (.var 0) (.var 1)) t
theorem expressible : Expressible pack :=
  Expressible.binary _ (Expressible.const _) Expressible.variableArg

theorem smallSub (p : Term n) :
    (fun i => (small (.var 0) i).subst (Loop.single p)) = small p := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j <;>
    simp only [small,slots,fst,snd,Fin.cases_zero,Fin.cases_succ,Term.subst_unary] <;> rfl

theorem largeSub (p : Term n) :
    (fun i => (large (.var 0) i).subst (Loop.single p)) = large p := by
  funext j
  refine Fin.cases (congrFun (smallSub p) 0)
    (Fin.cases (congrFun (smallSub p) 1) (Fin.cases ?_ (fun k => Fin.elim0 k))) j
  simp only [large,snd,Fin.cases_succ,Fin.cases_zero,Term.subst_unary]
  rfl

def decode (t : Term 2) : Vector.Equal hypotheses (small (pack t)) Term.var := by
  have e := pairFields.left (Γ := hypotheses) (pair (.var 0) (.var 1)) t
  exact Fin.cases ((mapOne .leftCode e).eqTrans (pairFields.left _ _))
    (Fin.cases ((mapOne .rightCode e).eqTrans (pairFields.right _ _)) (fun i => Fin.elim0 i))

def restore (a t : Term 2) : Proof hypotheses (.eq (a.subst (small (pack t))) a) := by
  have h := (decode t).term a
  rw [Term.subst_var] at h
  exact h

def contextEq (g : Term 3) (t : Term 2) :
    Proof hypotheses (.eq (g.subst (large (pack t))) (g.subst (MinimumFold.Pack.bind t))) := by
  apply Vector.Equal.term
  exact Fin.cases (decode t 0) (Fin.cases (decode t 1)
    (Fin.cases (pairFields.right _ _) (fun i => Fin.elim0 i)))

variable (B : Input)
def need (p : Term n) := Formula.conj (source.subst (small p))
  (envOk (B.width.subst (small p)) (B.context.subst (large p)))

def plan : Layout :=
  let s := small (.var (n := 1) 0)
  ⟨B.need (.var 0),B.width.subst s,B.context.subst (large (.var 0)),B.paths.subst s,
    B.root.subst s,B.node.subst s,B.left.subst s,B.right.subst s⟩

theorem needs (p : Term n) : B.plan.loop.needs p = B.need p := by
  simp only [Loop.needs,Layout.loop,plan,need,Formula.subst,Specialize.formulaComp,
    envOk,Term.subst_binary,Term.subst_one,Specialize.termComp,smallSub,largeSub]

theorem sizeAt (p : Term n) : B.plan.loop.size p = B.width.subst (small p) := by
  rw [Loop.size,Layout.loop,plan,Specialize.termComp,smallSub]
theorem stackAt (p : Term n) : B.plan.loop.env p = B.context.subst (large p) := by
  rw [Loop.env,Layout.loop,plan,Specialize.termComp,largeSub]

theorem atSmall (a : Term 2) (p : Term n) :
    Layout.atInput p (a.subst (small (.var 0))) = a.subst (small p) := by
  rw [Layout.atInput,Specialize.termComp,smallSub]

def project {A : Formula 2} (h : Proof hypotheses A) (p : Term n)
    (r : Proof Δ (source.subst (small p))) : Proof Δ (A.subst (small p)) :=
  (Specialize.closed (small p) (show Proof [] (.imp source A) from .impIntro h)).impElim r

end Input
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer