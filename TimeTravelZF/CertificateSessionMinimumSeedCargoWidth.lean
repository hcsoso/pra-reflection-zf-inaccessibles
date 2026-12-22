import TimeTravelZF.CertificateSessionMinimumSeedCargoCore
import TimeTravelZF.CertificateLoadCapacity

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Parameter
open Slot (Ports)
open Template (Ambient HistoryRow)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (SeedRoom)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (BaseProof.core)
namespace LaunchBase

def cargoWidth (k : Nat) : Nat :=
  max (loadCapacity k).width
    (max (Slot.formulaPeak (BaseProof.core k) + 1)
      (Slot.maximum (fun i => Slot.termPeak (baseVector k i)) + 1))

theorem cargoRoom {S : Slot 2} {k : Nat} (h : cargoWidth k ≤ S.arity) :
    SeedRoom k S ∧ Slot.formulaPeak (BaseProof.core k) < S.arity ∧
      ∀ i, Slot.termPeak (baseVector k i) < S.arity := by
  obtain ⟨room, rest⟩ := Nat.max_le.mp h
  obtain ⟨core, terms⟩ := Nat.max_le.mp rest
  exact ⟨((loadCapacity k).fits _ room).toSeedRoom, core, fun i =>
    Nat.le_trans (Nat.succ_le_succ (Slot.below (fun j => Slot.termPeak (baseVector k j)) i)) terms⟩

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
