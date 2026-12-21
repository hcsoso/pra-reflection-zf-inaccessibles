import TimeTravelZF.CertificateSessionSetWrite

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



open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming sites → oldSites
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetWrite (conditions)

def insertService {raw admission : Program 1} (room : SeedRoom k slot) (a g t r : Term n)
    (old : Procedure slot Δ (checked fuel scanner a g))
    (sites : Procedure slot Δ (oldSites (Mode.Screen.site k raw admission) g))
    (facts : Procedure slot Δ (conditions k t r)) :
    let next := Travel.snoc g (Inputs.Archive.Links.target t r)
    Procedure slot Δ (.conj (checked fuel scanner a next)
      (oldSites (Mode.Screen.site k raw admission) next)) := by
  let z := Inputs.Archive.Links.target t r
  have gt := room.wide
  have early := facts.conjRight.conjLeft
  have no : Procedure slot Δ (Mode.Screen.extraRow z).neg :=
    .impElim (.small gt (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.conjLeft (.logical (.premise .zero))))))) early
  have test := Mode.Screen.fixedSite gt k raw admission no facts.conjRight.conjRight.conjLeft
  have gate := Procedure.chainEq gt test facts.conjRight.conjRight.conjRight
  have guard : Procedure slot Δ (guardedBy z (original a)) :=
    .impElim (.small gt (.impIntro (.impIntro (.impIntro (.absurd
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))))))) early
  refine join gt (saveEntry room a g t r old ?_ guard) (extendLog room _ g z .zero sites gate)
  exact .impElim (.small gt (.impIntro (.impIntro (.absurd
    (.impElim (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))))))) facts.conjLeft

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded