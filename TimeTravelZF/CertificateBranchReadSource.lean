import TimeTravelZF.CertificateBranchReadSlot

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


def readSource (room : SeedRoom k slot) (p log t r : Term n)
    (book : Procedure slot Δ (journal fuel scanner p log))
    (range : Procedure slot Δ (Inputs.inRange log (Inputs.Archive.Links.number r)))
    (hit : Procedure slot Δ (Travel.slot log (Inputs.Archive.Links.number r)
      (Inputs.Archive.Links.target t r))) :
    Procedure slot Δ (Arithmetic.Certificate.Symbolic.source fuel scanner p
      (Annotation.origin t) (sourceF r) (Annotation.left t) (Annotation.frame t)
      (Inputs.Archive.Links.context r)) :=
  decodeEntry room p t r (readSlot room (inspector fuel scanner) log p _ _ book range hit)

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
