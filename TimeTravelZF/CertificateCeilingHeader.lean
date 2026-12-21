import TimeTravelZF.CertificateCeilingCertify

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

open SourceProgram.Checked.NumeralOrder (boundOk leftMove)
open ClaimCode.Matching (headArgs)
open Slot.compiled (two fixed)
namespace Ceiling

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (header)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command (Launch.root)
open AnswerCode.Route.Service (rootWidth source ρ)

def physical (k : Nat) : Term 2 := (Inaccessible.Deduction.Permanent.Merge.Reserve.History.header (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.root k (.var 0) (.var 1))).budget

def boundLaw (k : Nat) : Proof [] (lower (physical k) (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.amount (.var 0))) :=
  TreeScan.replaceBound
    (Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.readRoot
      k (.var 0) (.var 1)).budget.symmEq (.refl _) (withinNext (withinSelf _))

def roots (k : Nat) (r : Term 2) : Fin 2 → Term 2 :=
  Fin.cases (price k r) (Fin.cases r Fin.elim0)

def physicalAt (k : Nat) (r : Term 2) := Pattern.expr (roots k r) (physical k)

def fromHeader (k : Nat) (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r)) :
    Row Δ w g (bound (physicalAt k r) (amountAt k r)) := by
  have args : ∀ j, Proof Δ (expression w (roots k r j)) :=
    fun j => Fin.cases (callOk (Fuel.priceOk k rootWidth source) hr)
      (Fin.cases hr (fun i => Fin.elim0 i)) j
  exact Template.Standard.applyFixed (directValid args) (fromEnv ctx) (boundLaw k)

theorem subPrice (k : Nat) (x : Term 2) :
    (Layout.priced k x).subst ρ = price k (x.subst ρ) := by
  simp only [Layout.priced,Layout.symbol,Layout.applyOne,appCode,cons,
    Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst]
  rfl

theorem subHeader (k : Nat) (x : Term 2) :
    (Pattern.expr (Fin.cases (Layout.priced k x) (Fin.cases x Fin.elim0)) (physical k)).subst ρ =
    physicalAt k (x.subst ρ) := by
  rw [Pattern.substExpr]
  unfold physicalAt
  apply congrArg (fun σ => Pattern.expr σ (physical k))
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
  · exact subPrice k x
  · rfl

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
