import TimeTravelZF.CertificateSessionMinimumPaidSeedWith
import TimeTravelZF.CertificateSessionWidthServices
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

namespace MinimumBody

def restartWitnessWith (room : SeedRoom D.k slot) (ret : Guarded.Return.Room D.k slot) (A : Aux.F)
    (itemsLaw : Procedure slot Δ (MinimumRows.law D.k A (D.minimumArgs a table t)))
    (resume : Slot.formulaPeak (resumeLaw D.k A Term.var) < slot.arity)
    (state : Procedure slot Δ (D.waitingState a table t))
    (gate : Procedure slot Δ (matchesAt (entry D A) t))
    (obs : Procedure slot Δ (D.minimumObserved a (.unary .succ (clock t))
      (D.minimumWord (entry D A).resume a t)))
    (cargo : Procedure slot Δ (D.branchCargo a table t)) :
    Procedure slot Δ (.conj (.eq (.binary (entry D A).next a t) (next D A a t))
      (D.observedReady a table (originAt t) (D.minimumOutput A a t))) := by
  have seen := moveObserved (D := D) (a := a) (i := .unary .succ (clock t)) room.wide
    obs (resumeEq D A a t resume)
  exact join room.wide (nextEq room.wide D A a t)
    (minimumReadyWith (D := D) (a := a) (table := table) (t := t) room ret A itemsLaw state
      (concreteHit (t := t) room.wide A gate) seen cargo)

def restartEntryWith (room : SeedRoom D.k slot) (ret : Guarded.Return.Room D.k slot) (A : Aux.F)
    (itemsLaw : Procedure slot Δ (MinimumRows.law D.k A (D.minimumArgs a table t)))
    (resume : Slot.formulaPeak (resumeLaw D.k A Term.var) < slot.arity)
    (state : Procedure slot Δ (D.waitingState a table t))
    (hit : Procedure slot Δ (matchesAt (entry D A) t))
    (obs : Procedure slot Δ (D.minimumObserved a (.unary .succ (clock t))
      (D.minimumWord (entry D A).resume a t)))
    (cargo : Procedure slot Δ (D.branchCargo a table t)) :
    Procedure slot Δ (CommandProof.advances D a table t (.binary (entry D A).next a t)) := by
  have gt := room.wide
  have witness := restartWitnessWith (D := D) (a := a) (table := table) (t := t)
    room ret A itemsLaw resume state hit obs cargo
  let r := D.minimumOutput A a t
  have h := witness.conjRight
  have data := h.conjRight
  have grade := data.conjRight
  have pair := grade.conjRight
  have pos := pair.conjRight
  have ready : Procedure slot Δ (CommandProof.updated D a table (originAt t) r) :=
    join gt h.conjLeft (join gt data.conjLeft (join gt grade.conjLeft
      (join gt pair.conjLeft (join gt pos.conjLeft (Service.constant gt pos.conjRight)))))
  exact CommandProof.writeOutput (D := D) (a := a) (table := table) (t := t) (r := r)
    (origin := originAt t) gt ret.fields witness.conjLeft ready
    (Service.reflexive (Δ := Δ) gt (.unary .succ (clock t)))

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
