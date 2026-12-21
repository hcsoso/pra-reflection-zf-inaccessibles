import TimeTravelZF.CertificateCeilingHeader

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

open AnswerCode.Route.Service (ρ)
open Pattern (extend replace)

theorem plugExpr {m j : Nat} (σ : Fin m → Term 2) (τ : Fin j → Term m) (t : Term j) :
    Pattern.expr σ (t.subst τ) = Pattern.expr (fun i => Pattern.expr σ (τ i)) t := by
  induction t with
  | var i => rfl
  | app f xs ih => simp only [Term.subst,Pattern.expr,ih]

def perm : Fin 2 → Term 5 := Fin.cases (.var 3) (Fin.cases (.var 2) Fin.elim0)

theorem indexBudget (k : Nat) : Layout.pattern k 21 = (physical k).subst perm := by
  unfold physical
  simp only [Inaccessible.Deduction.Permanent.Merge.Reserve.History.header,
    TreeScan.Travel.fst,Term.subst_unary,Restart.Cutoff.rootSub]
  rfl

theorem directHeader (k : Nat) (p : Nat → Term 2) (d : Nat) :
    replace ρ (Layout.slotsFor k p) d 21 = physicalAt k ((p (d+1+1)).subst ρ) := by
  rw [← subHeader]
  unfold replace Layout.slotsFor Pattern.plug
  rw [indexBudget,plugExpr]
  apply congrArg (fun σ => (Pattern.expr σ (physical k)).subst ρ)
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def directPrice (k : Nat) (p : Nat → Term 2) (d : Nat)
    (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w ((p (d+1+1)).subst ρ))) :
    Row Δ w g (bound (replace ρ (Layout.slotsFor k p) d 21) (amountAt k ((p (d+1+1)).subst ρ))) := by
  rw [directHeader]
  exact fromHeader k ctx hr

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
