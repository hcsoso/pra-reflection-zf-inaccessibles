import TimeTravelZF.CertificateAdmissionPaid

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

open AnswerCode.Route.Compiler (permitted)
open SourceProgram.Checked.NumeralOrder (boundOk)
open SourceProgram.Checked.RankRead (grade charge)
open SourceProgram (value valueOk)
variable {i m f : Term 2}

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open AnswerCode.Route.Service (ρ source body rootWidth localData)
open AnswerCode.Route.Compiler.Layout (localInputs)

theorem substCompare (σ : Fin 2 → Term 2) (a b : Term 2) :
    (compareP a b).subst σ = compareP (a.subst σ) (b.subst σ) := by
  simp only [compareP,GateCode.less,GateCode.threeArgs,GateCode.app,litP,cons,
    Term.subst_binary,numberSubst]

theorem substMeet (σ : Fin 2 → Term 2) (a b : Term 2) :
    (meetP a b).subst σ = meetP (a.subst σ) (b.subst σ) := by
  simp only [meetP,GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,litP,cons,
    Term.subst_binary,numberSubst]

theorem substBudget (σ : Fin 2 → Term 2) (a : Term 2) :
    (budgetGate a).subst σ = budgetGate (a.subst σ) := by
  simp only [budgetGate,substMeet,lowerP,substCompare,PathCode.binary,GateCode.app,litP,cons,
    Term.subst_binary,numberSubst]

theorem substExtra (σ : Fin 2 → Term 2) (a : Term 2) :
    (extra a).subst σ = extra (a.subst σ) := by
  simp only [extra,substMeet,substCompare,PathCode.unary,GateCode.app,litP,cons,
    Term.subst_binary,numberSubst]

theorem substGate (σ : Fin 2 → Term 2) (a b : Term 2) :
    (gateAt a b).subst σ = gateAt (a.subst σ) (b.subst σ) := by
  simp only [gateAt,GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,cons,
    Term.subst_binary,numberSubst,substExtra,substBudget]

theorem localGate (z : Uniform.Fields) :
    z.admission.subst ρ = gateAt (RootCode.gate (z.test.subst ρ))
      (.binary Fuel.allowance rootWidth source) := by
  change (gateAt (RootCode.gate z.test) limit).subst ρ = _
  rw [substGate]
  simp only [RootCode.gate,RootCode.guardTerm,limit,numberSubst,Term.subst_one,
    Term.subst_ternary,Term.subst_binary,Term.subst]
  rfl

def localAdmission (z : Uniform.Fields) (ctx : Proof localInputs (envOk w g))
    (hr : Proof localInputs (expression w r))
    (src : Row localInputs w g (equals (sourceAt r) (value body)))
    (late : Row localInputs w g (lateAt r)) (price : Row localInputs w g (pricedAt r)) :
    Row localInputs w g (yes (z.admission.subst ρ) r) := by
  rw [localGate]
  exact admitAt ctx hr (RootCode.gateOk _) localData src late price

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
