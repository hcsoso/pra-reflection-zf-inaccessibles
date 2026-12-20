import TimeTravelZF.CertificateSessionJournalAppend

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Entries
open Inputs.Archive.Entries renaming valid → entryValid, step → entryStep, allAt → every
open Arithmetic.Certificate.Parameter.Gates (choose branchCheck tests)
variable {q r₀ t : Program 2} {x y i : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}
open Frozen (sourceArgs)
variable {p : Term n}

namespace Variable
open Arithmetic.Certificate.Symbolic (source inspector journal)
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TreeScan.Travel.Agreement
open TreeScan.Travel.Funding (demand)
variable {fuel other : Program 1}



def encodeEntry (room : SeedRoom k slot) (p t r : Term n)
    (h : Procedure slot Δ (Arithmetic.Certificate.Symbolic.source fuel scanner p (Annotation.origin t) (sourceF r)
      (Annotation.left t) (Annotation.frame t) (Inputs.Archive.Links.context r))) :
    Procedure slot Δ (entryValid (inspector fuel scanner) p (Inputs.Archive.Links.target t r)) := by
  let z := Inputs.Archive.Links.target t r
  let σ := sourceArgs p z
  let τ := TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.args
    p (Annotation.origin t) (sourceF r) (Annotation.left t) (Annotation.frame t) (Inputs.Archive.Links.context r)
  have gt := room.wide
  have l := room.fields
  have eq : Procedure slot Δ (.eq z (Inputs.Archive.Links.target t r)) := .small gt (.refl z)
  have rest := Procedure.second l eq
  have row := Procedure.second l rest
  have site := Procedure.first l row
  have body := Procedure.second l (.second l (.second l site))
  have ent := Procedure.first l (.second l row)
  have args : ∀ i, Procedure slot Δ (.eq (σ i) (τ i)) :=
    Procedure.consEq (.small gt (.refl p)) (Procedure.consEq (.first l site)
      (Procedure.consEq (.first l rest) (Procedure.consEq (.first l body)
        (Procedure.consEq (.second l body) (Procedure.consEq (.first l (.second l ent))
          (fun j => Fin.elim0 j))))))
  have old : Procedure slot Δ ((schema fuel scanner).subst τ) := by
    rw [instantiate]
    exact h
  have result := Procedure.transport _ gt (fun i => Procedure.symm gt (args i)) old
  rw [instantiate] at result
  exact .chainEq gt (.small gt (evaluate _ _ _))
    (.impElim (entry gt fuel scanner p z).conjLeft result)

def saveEntry (room : SeedRoom k slot) (a g t r : Term n)
    (old : Procedure slot Δ (checked fuel scanner a g))
    (src : Procedure slot Δ (Arithmetic.Certificate.Symbolic.source (packedCost fuel) scanner a
      (Annotation.origin t) (sourceF r) (Annotation.left t) (Annotation.frame t) (Inputs.Archive.Links.context r)))
    (guard : Procedure slot Δ (guardedBy (Inputs.Archive.Links.target t r) (original a))) :
    Procedure slot Δ (checked fuel scanner a (Travel.snoc g (Inputs.Archive.Links.target t r))) :=
  extendLog room _ _ _ _ old ((jointLaw room.wide fuel scanner _ a).conjLeft.impElim
    (join room.wide (encodeEntry room a t r src) guard))

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded