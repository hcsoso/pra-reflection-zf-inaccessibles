import TimeTravelZF.CertificateScreenDataMatch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 700000
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)


open Mode.Screen
open Slot.compiled (less)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

open Slot.compiled (siteInput siteIndex)
open Slot (termPeak)


open Template.Bundle (Family)
open Template (pairMove)
open Inaccessible.Induction
open FamilyCode (inspectAtomOk inner)

open Template.Bundle (Acts)
open Pattern (extend)
open Walk (Action)

def initialSlots := Layout.arguments k z.input
def currentSlots := extend (z.initialSlots k)

theorem skipSlots (σ : Pattern.Slots 2 3) :
    extend (fun d i => σ (d+1) i) =
      (fun d i => extend (extend σ) d (Family.skipOld i)) := by
  funext d i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

def skipPast :
    Acts hypotheses .shift 1 (z.currentSlots k)
      (fun d i => extend (z.currentSlots k) d (Family.skipOld i)) := by
  let v := Template.Root.arguments (Δ₂ := hypotheses) k width z.symbol
  have h : Acts hypotheses .shift 0 (z.initialSlots k)
      (fun d i => z.initialSlots k (d+1) i) := by
    intro d i
    rw [Nat.zero_add]
    exact v.stable.shift d d (Nat.le_refl _) i
  have e := skipSlots (z.initialSlots k)
  unfold currentSlots
  rw [← e]
  exact h.push

def skipProperty (A : Family hypotheses 29) :
    Proof hypotheses (.eq (.binary Shift.form ((A.propertyAt k).code (z.currentSlots k)) .one)
      (((A.propertyAt k).select Family.skipOld).code (extend (z.currentSlots k)))) :=
  (A.propertyAt k).move (z.skipPast k)

def edgeMatch :
    Proof hypotheses (.eq (Maximal.edge (language k))
      ((Family.plain (Δ := hypotheses) (Family.transition k)).code (extend (z.currentSlots k)))) :=
  pairMove 1 (.refl _) Template.Root.compactUnit.symmEq

open Parameter.Procedure (budget subBudget)
def budgetMatch :
    Proof hypotheses (.eq
      (Pattern.expr (extend (Template.Root.later k width z.symbol 1) 0)
        (Template.Root.priceAt k (.var 1) (.var 2)))
      (Pattern.expr (extend (z.currentSlots k) 0) (budget k (.var 2) (.var 3)))) := by
  let src : Fin 2 → Term 3 := Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)
  have l : Template.Root.priceAt k (.var 1) (.var 2) =
      (budget k (.var (n := 2) 0) (.var 1)).subst src :=
    (subBudget src k (.var 0) (.var 1)).symm
  have r : budget k (.var 2) (.var 3) =
      (budget k (.var (n := 2) 0) (.var 1)).subst chooseInput :=
    (subBudget chooseInput k (.var 0) (.var 1)).symm
  rw [l,r,exprSub,exprSub]
  apply exprAgreement
  intro i
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (fun j => Fin.elim0 j)) i

def legalMatch :
    Proof hypotheses (.eq (Template.Root.rawLegal k width z.symbol 1 (language k).legal)
      ((Family.plain (Δ := hypotheses) (Family.legalNext k)).code (extend (z.currentSlots k)))) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (z.budgetMatch k) (.refl _))))) (.refl _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields