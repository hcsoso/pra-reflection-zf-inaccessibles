import TimeTravelZF.CertificateProjectedTruth
import TimeTravelZF.CertificatePatternSubst

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b : Term n}


open Pattern (substCons substNum substForm)
def template : Term 1 := shell (.var 0) (.unary checks (.var 0)) (.unary truthP (.var 0))
def generator := TreeScan.Travel.Inputs.Test.term template

theorem correct : AnswerCode.Correct generator := by
  intro A j
  exact shellEval A j (l := .unary checks (.var 0)) (r := .unary truthP (.var 0))
    ((SourceProgram.slotEval checks _).trans (checksEval A j))
    ((SourceProgram.slotEval truthP _).trans (truthEval A j))

theorem replaceBindings (ρ : Fin 1 → Term n) :
    Pattern.replace ρ (bindings (.var 0)) = bindings (ρ 0) := by
  funext d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) i <;>
    simp only [Pattern.replace,bindings,Fin.cases_zero,Fin.cases_succ,Pattern.index,
      SourceProgram.value,appCode,Term.subst_one,substCons,substNum,Term.subst_zero,Term.subst_unary,Term.subst]

theorem substTemplate (ρ : Fin 1 → Term n) :
    template.subst ρ = shell (ρ 0) (.unary checks (ρ 0)) (.unary truthP (ρ 0)) := by
  simp only [template,shell,Assembly.conj,Assembly.neg,arrow,bottom,
    substCons,substNum,substForm,replaceBindings,Term.subst_zero,Term.subst_unary,Term.subst]

def safe : AnswerCode.Safe generator := by
  intro m Γ w x
  let xs : Fin 1 → Term m := Fin.cases x Fin.elim0
  have e := TreeScan.Travel.Inputs.Test.termEq (Δ := Γ) xs template
  rw [substTemplate] at e
  exact Translation.moveWell e (shellOk x (checksOk w x) (truthOk _ x))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode