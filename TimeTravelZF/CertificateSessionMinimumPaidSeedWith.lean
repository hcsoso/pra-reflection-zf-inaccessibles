import TimeTravelZF.CertificateSessionMinimumReady
import TimeTravelZF.CertificateSessionMinimumMajorantPaid
import TimeTravelZF.CertificateSessionMinimumRebuildCodeTerms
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


open Arithmetic.Certificate
open Arithmetic.Certificate.Majorant
open MinimumFold.AmbientData.FramePack (readSlot)
open MinimumRebuildCode (Produces)
variable {d : Nat} {Γ : Aux.F → List (Formula n)}

def minimumArgs (D : Session) (a table t : Term n) : Fin 4 → Term n :=
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g (.unary .succ (clock t))
  Fin.cases g (triple v table t)

def minimumPagesWith (room : SeedRoom D.k slot) (A : Aux.F)
    (itemsLaw : Procedure slot Δ (MinimumRows.law D.k A (D.minimumArgs a table t)))
    (state : Procedure slot Δ (D.waitingState a table t))
    (gate : Procedure slot Δ (Service.Least.Search.bodyMatches A
      (branchArgument t) (branchProofs t) (branchFormula t)))
    (cargo : Procedure slot Δ (D.branchCargo a table t)) :
    Procedure slot Δ (pages D a table (D.minimumOutput A a t)) := by
  let r := D.minimumOutput A a t
  have start := reloadedItems (D := D) (a := a) (table := table) (t := t)
    room.wide state.conjRight.conjRight
  have items := (itemsLaw.impElim start).impElim gate
  have old := state.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have book : Procedure slot Δ (D.outputBook a r) :=
    join room.wide old.conjLeft.conjRight.conjRight.conjRight.conjLeft old.conjRight.conjLeft
  exact loadOutput (D := D) (a := a) (table := table) (r := r) room.wide
    state.conjLeft.conjRight.conjLeft.conjLeft state.conjRight.conjLeft book cargo items

def minimumReadyWith (room : SeedRoom D.k slot) (ret : Guarded.Return.Room D.k slot) (A : Aux.F)
    (itemsLaw : Procedure slot Δ (MinimumRows.law D.k A (D.minimumArgs a table t)))
    (state : Procedure slot Δ (D.waitingState a table t))
    (gate : Procedure slot Δ (Service.Least.Search.bodyMatches A
      (branchArgument t) (branchProofs t) (branchFormula t)))
    (obs : Procedure slot Δ (D.minimumObserved a (.unary .succ (clock t))
      (message (originAt t) (D.minimumOutput A a t))))
    (cargo : Procedure slot Δ (D.branchCargo a table t)) :
    Procedure slot Δ (D.observedReady a table (originAt t) (D.minimumOutput A a t)) := by
  let gt := room.wide
  let r := D.minimumOutput A a t
  have data := minimumPagesWith (D := D) (a := a) (table := table) (t := t) room A itemsLaw state gate cargo
  have row := state.conjLeft.conjRight.conjLeft
  have one := row.conjRight.conjRight.conjRight.conjRight.conjLeft
  have grade := Procedure.bound gt (.symm gt one) (.small gt (.refl _)) (Service.reflexive gt .one)
  have pair := (Guarded.Return.members (Δ := Δ) ret.memberBound r.target (Exit.neg r.target) .one).impElim
    (.small gt (.refl _))
  exact join gt data.conjLeft (join gt data.conjRight.conjRight
    (join gt grade (join gt pair.conjRight.conjRight (join gt pair.conjRight.conjLeft obs))))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
