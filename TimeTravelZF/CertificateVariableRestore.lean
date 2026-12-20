import TimeTravelZF.CertificateVariableJoint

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

def separate (room : SeedRoom k slot) (h : Procedure slot Δ (checked fuel scanner a g)) :
    Procedure slot Δ (block fuel scanner a g) := by
  refine join room.wide ?_ ?_
  · refine combine (t := inspector (packedCost fuel) scanner) (z := a) room ?_ h h
    intro Γ v saved _
    exact ((jointLaw room.wide fuel scanner v (rise a)).conjRight.impElim saved).conjLeft
  · refine combine (t := filterCode) (z := original a) room ?_ h h
    intro Γ v saved _
    have e : original (rise a) = rise (original a) := by
      simp only [Frozen.original,rise,fst,snd,Term.rename_unary]
    rw [← e]
    exact (filterLaw room.wide v (original (rise a))).conjLeft.impElim
      (((jointLaw room.wide fuel scanner v (rise a)).conjRight.impElim saved).conjRight)

def promote (room : SeedRoom k slot) (lt : Slot.formulaPeak Entries.maskSchema < slot.arity)
    (src : Row n) (labels aux : Term n) (h : Procedure slot Δ (journal fuel scanner p g)) :
    Procedure slot Δ (block fuel scanner (Travel.pair p (Frozen.contents src labels g aux)) g) := by
  have gt := room.wide
  let a := Travel.pair p (Frozen.contents src labels g aux)
  have e : Procedure slot Δ (.eq (Frozen.original a) g) :=
    .first room.fields (.second room.fields (.second room.fields
      (.second room.fields (.small gt (.refl a)))))
  exact join gt (pack room _ h)
    (.chainEq gt (.binary gt _ (.small gt (.refl _))
      (.binary gt .pairCode (.small gt (.refl _)) e)) (Entries.masked lt g))

/-- The restored source may be longer than the base saved in the input. -/
def restore (room : SeedRoom k slot) (src : Row n) (labels base aux : Term n)
    (h : Procedure slot Δ (checked fuel scanner (Travel.pair p (Frozen.contents src labels base aux)) g)) :
    Procedure slot Δ (.conj (journal fuel scanner p g) (filteredAt base g)) := by
  let a := Travel.pair p (Frozen.contents src labels base aux)
  have gt := room.wide
  have rows := separate room h
  have e : Procedure slot Δ (.eq (Frozen.original a) base) :=
    .first room.fields (.second room.fields (.second room.fields
      (.second room.fields (.small gt (.refl a)))))
  exact join gt (unpack room p _ rows.conjLeft)
    (.chainEq gt (.binary gt _ (.small gt (.refl _))
      (.binary gt .pairCode (.small gt (.refl _)) (.symm gt e))) rows.conjRight)

end Variable
end Entries
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
