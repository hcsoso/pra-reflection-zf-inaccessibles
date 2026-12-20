import TimeTravelZF.CertificatePolicySource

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
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming free → packedFree, inst → packedInst, holds → packedHolds, rule → packedRule, schema → packedSchema, inspect → packedInspect
open Script.Scan TreeScan.Library Inputs Inputs.Archive.Links
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen (guardedBy addressOf late original filterCode filteredAt requirement)
open Arithmetic.Certificate.Parameter.Gates (reflect relates)
variable {M : Model} {scanner : Program 3}
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming free → baseFree, inst → baseInst, holds → baseHolds, rule → baseRule, schema → baseSchema, inspect → baseInspect
open Frozen (sourceArgs)
variable {p : Term n}

def packSource (room : SeedRoom k slot) (data : Term n)
    (h : Procedure slot Δ (baseHolds M k scanner p g)) :
    Procedure slot Δ (packedHolds M k scanner (Travel.pair p data) g) := by
  refine combine (t := packedInspect M k scanner) (z := Travel.pair p data) room ?_ h h
  intro Γ v a _
  simp only [rise,Travel.pair,Term.rename_binary]
  exact packSourceRow room (rise p) (rise data) a

def unpackSource (room : SeedRoom k slot) (p data : Term n)
    (h : Procedure slot Δ (packedHolds M k scanner (Travel.pair p data) g)) :
    Procedure slot Δ (baseHolds M k scanner p g) := by
  refine combine (t := baseInspect M k scanner) (z := p) room ?_ h h
  intro Γ v a _
  simp only [rise,Travel.pair,Term.rename_binary] at a
  exact unpackSourceRow room (rise p) (rise data) a

def maskSchema : Formula 1 := filteredAt (.var 0) (.var 0)

def maskProof : Proof [] maskSchema := Frozen.maskRoot _

def masked (lt : Slot.formulaPeak maskSchema < slot.arity) (g : Term n) :
    Procedure slot Δ (filteredAt g g) := by
  let f : Fin 1 → Term n := Fin.cases g Fin.elim0
  have r : Procedure slot Δ (maskSchema.subst f) := .fixed f maskProof lt
  simp only [maskSchema,filteredAt,Inputs.Archive.Entries.allAt,Inputs.passes,Inputs.bad,
    Formula.subst,Travel.pair,size,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at r
  exact r

def promote (room : SeedRoom k slot) (lt : Slot.formulaPeak maskSchema < slot.arity)
    (src : Row n) (labels aux : Term n) (h : Procedure slot Δ (Frozen.stored M k scanner p g)) :
    Procedure slot Δ (Frozen.journal M k scanner (Travel.pair p (Frozen.contents src labels g aux)) g) := by
  have gt := room.wide
  let a := Travel.pair p (Frozen.contents src labels g aux)
  have e : Procedure slot Δ (.eq (Frozen.original a) g) :=
    .first room.fields (.second room.fields (.second room.fields
      (.second room.fields (.small gt (.refl a)))))
  exact join gt (packSource room _ h.conjLeft)
    (.chainEq gt (.binary gt _ (.small gt (.refl _))
      (.binary gt .pairCode (.small gt (.refl _)) e)) (masked lt g))

end Entries

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
