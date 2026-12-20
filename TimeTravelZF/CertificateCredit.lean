import TimeTravelZF.CertificateLogged

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.FamilyCode
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}
open Layout (scheme slotsFor)
variable {k : Nat} {u : Nat → Term 2} {w a b c : Term 2} {Γ : List (Formula 2)}

open TreeScan.Travel.Agreement
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest

open Pattern (eval)
variable {σ : Pattern.Slots 2 29} {g : Term 2}

def credit (σ : Pattern.Slots 2 29) (g : Term 2) :=
  logged σ g (Pattern.form (Pattern.extend σ) cost)
def creditOk (ok : Pattern.Valid Γ w σ) (h : Proof Γ (symbolOk .one g)) :
    Proof Γ (well w (credit σ g)) :=
  loggedOk ok h (Pattern.formProof (Pattern.extendOk ok) cost)

theorem creditEval (σ : Pattern.Slots 2 29) {ρ : Fin 2 → Nat} {test : Program 1}
    (eq : eval ρ g = program test) :
    eval ρ (credit σ g) = eval ρ (Pattern.form σ (solvent test (.var 10))) := by
  rw [credit,loggedEval σ eq cost rfl,solvent,Stored.valid,atBalance]
  rfl

theorem savedEval (σ : Pattern.Slots 2 29) {ρ : Fin 2 → Nat} {test : Program 1}
    (eq : eval ρ g = program test) (T : Signed.Formula)
    (r : eval ρ a = eval ρ (Pattern.form (Pattern.extend σ) (saved T (.var 0)))) :
    eval ρ (logged σ g a) = eval ρ (Pattern.form σ (intact test T (.var 10))) := by
  rw [loggedEval σ eq _ r,intact,Stored.valid,Provenance.atRow]
  rfl

end TimeTravelZF.Arithmetic.Certificate.FamilyCode