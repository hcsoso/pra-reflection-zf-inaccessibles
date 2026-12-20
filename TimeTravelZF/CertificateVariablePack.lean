import TimeTravelZF.CertificateVariableSource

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

def transfer (gt : 3 < slot.arity) (p a : Term n)
    (eq : Procedure slot Δ (.eq (.unary other a) (.unary fuel p)))
    (h : Procedure slot Δ (entryValid (inspector fuel scanner) p z)) :
    Procedure slot Δ (entryValid (inspector other scanner) a z) := by
  have old := (entry gt fuel scanner p z).conjRight.impElim
    (.chainEq gt (.small gt (evaluate _ _ _).symmEq) h)
  refine .chainEq gt (.small gt (evaluate _ _ _))
    (.impElim (entry gt other scanner a z).conjLeft ?_)
  exact .impElim (.impElim (.small gt (.impIntro (.impIntro
    (shift (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))) eq) old

def pack (room : SeedRoom k slot) (data : Term n)
    (h : Procedure slot Δ (journal fuel scanner p g)) :
    Procedure slot Δ (journal (packedCost fuel) scanner (Travel.pair p data) g) := by
  refine combine (t := inspector (packedCost fuel) scanner) (z := Travel.pair p data) room ?_ h h
  intro Γ v a _
  simp only [rise,Travel.pair,Term.rename_binary]
  exact transfer room.wide (rise p) _
    (Slot.unpackCost room.wide room.fields fuel (rise p) (rise data)) a

def unpack (room : SeedRoom k slot) (p data : Term n)
    (h : Procedure slot Δ (journal (packedCost fuel) scanner (Travel.pair p data) g)) :
    Procedure slot Δ (journal fuel scanner p g) := by
  refine combine (t := inspector fuel scanner) (z := p) room ?_ h h
  intro Γ v a _
  simp only [rise,Travel.pair,Term.rename_binary] at a
  exact transfer room.wide _ (rise p)
    (.symm room.wide (Slot.unpackCost room.wide room.fields fuel (rise p) (rise data))) a

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
