import TimeTravelZF.CertificateSessionFifthMode

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}


namespace CommandProof

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Joint renaming remaining → lowCases
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (waitingAt)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
variable {raw : Program 1}

/-- Once mode two has been excluded, the dynamic catalogue gate cannot
    affect this call. Transfer just this address to the fixed gate. -/
def legacyAccess (gt : 3 < slot.arity) (k : Nat) (raw : Program 1) (t : Term n)
    (no : Procedure slot Δ (catalog (Frozen.callAddress t)).neg)
    (yes : Procedure slot Δ (Service.dispatch (Mode.Screen.ordinary k raw) t)) :
    Procedure slot Δ (Frozen.serve Mode.baseline k t) := by
  let z := Frozen.callAddress t
  have e := off gt (catalogRead gt z) raw (legacyGate Mode.baseline k) no
  have eq := sameTest gt e
  exact join gt yes.conjLeft (.chainEq gt (.symm gt eq) yes.conjRight)

def supported (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (FifthMode.law D.k Term.var) < slot.arity)
    (testEq : D.test = Mode.Screen.ordinary D.k raw)
    (old : Procedure slot Δ (D.active a table t))
    (yes : Procedure slot Δ (Service.dispatch D.test t))
    (skip : Procedure slot Δ (lowCases t)) :
    Procedure slot Δ (FifthMode.support t) := by
  let g := packed D.fuel D.k a
  let N := (History.header g).budget
  let dst := now D.k D.policy g (clock t)
  let σ : Fin 5 → Term n := Fin.cases N (Fin.cases table (Fin.cases dst.log
    (Fin.cases dst.board (Fin.cases t Fin.elim0))))
  have r := ((FifthMode.applyAt bound σ).impElim skip).impElim yes.conjLeft
  rw [testEq] at yes
  have fixed := legacyAccess gt D.k raw t r.conjLeft yes
  have cargo := old.conjLeft.conjLeft
  have rows := cargo.conjRight.conjLeft
  have deny := old.conjRight.conjRight.conjRight.conjLeft
  have pages := cargo.conjLeft.conjLeft.conjRight.conjRight.conjRight.conjRight
  exact (((r.conjRight.impElim rows).impElim deny).impElim pages).impElim fixed

def collectMode (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (FifthMode.law D.k Term.var) < slot.arity)
    (testEq : D.test = Mode.Screen.ordinary D.k raw) (a table t : Term n) :
    Procedure slot (after4 D a table t) (modeAt 5 t) := by
  have data := lastInput gt D a table t
  have yes : Procedure slot (after4 D a table t) (Service.dispatch D.test t) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  exact fifth D a table t (supported gt bound testEq data.conjLeft yes data.conjRight.conjRight)

def collectBranch (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (FifthMode.law D.k Term.var) < slot.arity)
    (testEq : D.test = Mode.Screen.ordinary D.k raw) {cmd : Program 2}
    (body : Procedure slot (modeAt 5 t :: after4 D a table t)
      (advances D a table t (.binary cmd a t))) :
    Procedure slot (after4 D a table t) (advances D a table t (.binary cmd a t)) :=
  (Procedure.impIntro body).impElim (collectMode gt bound testEq a table t)

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded