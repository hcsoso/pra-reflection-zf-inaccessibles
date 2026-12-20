import TimeTravelZF.CertificateSessionJournalOrdinary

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

def address (room : SeedRoom k slot) (t r : Term n) :
    Procedure slot Δ (.eq (addressOf (Inputs.Archive.Links.target t r)) (Annotation.left t)) := by
  let z := Inputs.Archive.Links.target t r
  have h : Procedure slot Δ (.eq z z) := .small room.wide (.refl z)
  have f := room.fields
  have site := Procedure.first f (.second f (.second f h))
  exact .first f (.second f (.second f (.second f site)))

def liveEq {v w : Term n} (gt : 3 < slot.arity) (e : Procedure slot Δ (.eq v w))
    (h : Procedure slot Δ (nonzeroTerm w)) : Procedure slot Δ (nonzeroTerm v) := by
  refine .impElim (.impElim (.small gt ?_) e) h
  exact .impIntro (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
    (.eqTrans (.symmEq (.logical (.premise (.succ (.succ .zero))))) (.logical (.premise .zero))))))

def insertOrdinary (room : SeedRoom k slot) (gate : Program 1) (a g t r : Term n)
    (old : Procedure slot Δ (checked fuel scanner a g))
    (sites : Procedure slot Δ (oldSites gate g))
    (src : Procedure slot Δ (Arithmetic.Certificate.Symbolic.source (packedCost fuel) scanner a
      (Annotation.origin t) (sourceF r) (Annotation.left t) (Annotation.frame t) (Inputs.Archive.Links.context r)))
    (live : Procedure slot Δ (nonzeroTerm (Annotation.left t))) :
    let next := Travel.snoc g (Inputs.Archive.Links.target t r)
    Procedure slot Δ (.conj (checked fuel scanner a next) (oldSites gate next)) := by
  have both := ordinary room gate g _ a sites (liveEq room.wide (address room t r) live)
  exact join room.wide (saveEntry room a g t r old src both.conjRight) both.conjLeft

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded