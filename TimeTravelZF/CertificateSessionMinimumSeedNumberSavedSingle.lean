import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedMap
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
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



open Template.Unfold (finish skip hit arity mapped applyRead grow)
open Base.Equations (result rows)
open CompileTerm.Checked (out arg valid)
open Uniform.Fields.SeedScanner
variable {a₀ b₀ c₀ d₀ x₀ y₀ z₀ w₀ g₀ v₀ f₀ : Term n}

open Pattern (expr)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Agree

open RootCut (four)
open GroupCode (operation)
open Inaccessible.Induction.Transfer
open MenuSaved (single)
variable (f : Term 4 → Term 4)

def plug (x : Term n) := expr (four x x x x) (f (.var 0))

def singleEq (x : Term n) : Proof Δ (.eq (.unary (single f) x) (plug f x)) := by
  have h := termEq (Δ := Δ) (Fin.cases x Fin.elim0)
    (GroupCode.operation (fun t _ _ _ => f t) (.var 0) (.var 0) (.var 0) (.var 0))
  simp only [GroupCode.operation,Pattern.substExpr,Sequence.fourSub,Term.subst,Fin.cases_zero] at h
  exact h

def go (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ t u) :
    Reads Δ w₀ g₀ x₀ (.unary (single f) t) (plug f u) := by
  have arg : ∀ i, Reads Δ w₀ g₀ x₀ (four t t t t i) (four u u u u i) := by
    exact Fin.cases h (Fin.cases h (Fin.cases h (Fin.cases h (fun i => Fin.elim0 i))))
  exact change (act ctx hx arg (f (.var 0))) (singleEq f t)

def run (i t : Term n) := Term.binary (TupleCode.run (single f)) i t

def init (h : Reads Δ w₀ g₀ x₀ t u) : Reads Δ w₀ g₀ x₀ (run f .zero t) u :=
  change h (Sequence.base _ _)

def next (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ (run f i t) u) :
    Reads Δ w₀ g₀ x₀ (run f (.unary .succ i) t) (plug f u) :=
  change (go f ctx hx h) (Sequence.next _ _ _)

def row (ctx : Proof Δ (envOk w₀ g₀)) (hx : Proof Δ (expression w₀ x₀))
    (h : Reads Δ w₀ g₀ x₀ (run Specialize.rhs i t) u) :
    Reads Δ w₀ g₀ x₀ (Prefix.row i t)
      (plug (fun a => Specialize.valueAt (Specialize.lhs a)) u) := by
  let v : Fin 2 → Term n := Fin.cases i (Fin.cases t Fin.elim0)
  exact change (go _ ctx hx h) (unaryComp MenuSaved.project _ v (.refl _))

end TimeTravelZF.Arithmetic.Certificate.NumberSaved.Action
