import TimeTravelZF.CertificateNumeralOrder

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


namespace NumeralOrder
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open AllowanceRead (target)
def machine := Program.recNat baseTemplate.programOf stepTemplate.programOf
def build (i w g t : Term n) := Term.app machine (Fin.cases i (headArgs w g t))
def valid (i w g t : Term n) := Assembly.checked (build i w g t) w g (goal i t)

theorem subGoal {m : Nat} (σ : Fin n → Term m) :
    (goal i t).subst σ = goal (i.subst σ) (t.subst σ) := by
  simp only [goal,bound,Translation.bin,equals,AllowanceRead.target,appCode,cons,numberSubst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one]

theorem subReady {m : Nat} (σ : Fin n → Term m) :
    (ready w g t).subst σ = ready (w.subst σ) (g.subst σ) (t.subst σ) := by
  simp only [ready,envOk,expression,AllowanceRead.target,Term.subst_unary,Formula.subst,Term.subst_binary,Term.subst_one]

theorem subCheck {m : Nat} (σ : Fin n → Term m) :
    (Assembly.checked p w g (goal i t)).subst σ =
      Assembly.checked (p.subst σ) (w.subst σ) (g.subst σ) (goal (i.subst σ) (t.subst σ)) := by
  simp only [Assembly.checked,seq,cons,subGoal,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem subBuild {m : Nat} (σ : Fin n → Term m) :
    (build i w g t).subst σ = build (i.subst σ) (w.subst σ) (g.subst σ) (t.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl
    (fun u => Fin.cases rfl (fun v => Fin.elim0 v) u) l) k) j

theorem subValid {m : Nat} (σ : Fin n → Term m) :
    (valid i w g t).subst σ =
      valid (i.subst σ) (w.subst σ) (g.subst σ) (t.subst σ) := by
  rw [valid,subCheck,subBuild]; rfl

def baseValid (ctx : Proof Δ (ready w g t)) : Proof Δ (valid .zero w g t) := by
  let σ := headArgs w g t
  have e := baseTemplate.runAt σ (Δ := Δ) (by rw [subReady]; exact ctx)
  rw [subGoal,Term.subst_zero] at e
  exact (mapOne (course Base.proofStep) (.equation (.recZero baseTemplate.programOf
    stepTemplate.programOf σ))).eqTrans e

def stepValid (ctx : Proof Δ (ready w g t)) (h : Proof Δ (valid i w g t)) :
    Proof Δ (valid (.unary .succ i) w g t) := by
  let σ := headArgs w g t
  let τ : Fin 5 → Term n := Fin.cases i (Fin.cases (build i w g t) σ)
  have e := stepTemplate.runAt τ (Δ := Δ) (by
    rw [stepInput,Formula.subst,subReady,subCheck]
    exact .conjIntro ctx h)
  rw [subGoal,Term.subst_unary] at e
  exact (mapOne (course Base.proofStep) (.equation (.recSucc baseTemplate.programOf
    stepTemplate.programOf σ i))).eqTrans e

end NumeralOrder
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
