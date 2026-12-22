import TimeTravelZF.CertificateSessionRegularTrace
import TimeTravelZF.CertificateSessionRegularVault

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


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
variable {p labels extra : Term n} {src : Row n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.Symbolic (journal)
variable {base aux : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (supplied)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Redirect renaming outputs → redirectOutputs
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (queued)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming reg → mixedReg, action → mixedAction
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming saved → savedAt, run → runControl
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Control (callState)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)
open Travel.Agreement.ProofTree (Reframe.values)
variable {k : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (Output Case)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (two)
open CommandProof (pages outputAt ReturnRows)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord

def contextItems (D : Session) (a table args : Term n) (r : Output n) :=
  let g := packed D.fuel D.k a
  let dst := Restart.now D.k D.policy g r.time
  seedRows D.k (History.header g).budget table dst.log dst.board r.journal r.labels r.tape
    r.frame args r.values r.proofs

def contextPages (D : Session) (a table args : Term n) (r : Output n) :=
  loadedAt D.fuel D.site D.k D.init (runAt D.k D.send) (replyAt D.k D.reply) D.scanner
    a r.time table r.journal r.labels r.tape r.frame r.shelf args r.values r.proofs

def contextReady (D : Session) (a table origin args : Term n) (r : Output n) :=
  readyAt D.fuel D.site D.k D.init D.send D.reply D.scanner a r.time table
    r.journal r.labels r.tape r.frame r.shelf args r.values r.proofs r.target origin

def loadContextPages (gt : 3 < slot.arity) {r : Output n} {args : Term n}
    (passed : Procedure slot Δ (Inputs.passes (checks D.k D.policy) r.time (packed D.fuel D.k a)))
    (sync : Procedure slot Δ (D.outputLabel a r))
    (audit : Procedure slot Δ (D.outputBook a r))
    (cargo : Procedure slot Δ (D.outputCargo a table r))
    (items : Procedure slot Δ (D.contextItems a table args r)) :
    Procedure slot Δ (D.contextPages a table args r) := by
  have header := join gt passed (join gt sync.conjLeft (join gt sync.conjRight
    (join gt audit.conjLeft cargo.conjRight.conjLeft.conjLeft)))
  have records := join gt header (join gt cargo.conjLeft.conjRight.conjLeft cargo.conjLeft.conjLeft.conjLeft)
  have journal := audit.conjRight
  have fresh := join gt cargo items
  have files := Procedure.conjLeft (Procedure.conjLeft fresh)
  have rowsOK := Procedure.conjRight fresh
  have book := Procedure.conjRight (Procedure.conjLeft files)
  have scan := Procedure.conjRight (Procedure.conjRight files)
  have tail := Procedure.conjRight rowsOK
  have funds := Procedure.conjRight (Procedure.conjRight (Procedure.conjRight (Procedure.conjLeft fresh)))
  have reserve := Procedure.conjLeft funds
  exact join gt (join gt
    (join gt (join gt (.conjLeft records)
      (join gt journal (.conjRight (.conjRight records))))
      (join gt (.conjLeft rowsOK) (join gt (.conjLeft book)
        (join gt (.conjLeft tail) (join gt (.conjRight book) (.conjLeft (.conjRight tail)))))))
    (join gt (.conjRight scan) (join gt (.conjLeft reserve)
      (join gt (.conjLeft (.conjRight reserve)) (join gt (.conjRight (.conjRight reserve))
        (join gt (.conjLeft (.conjRight funds)) (join gt (.conjRight (.conjRight funds))
          (join gt (.conjLeft scan) (.conjRight (.conjRight tail))))))))))
    (.conjLeft (.conjRight (.conjLeft fresh)))



def finishContext (gt : 3 < slot.arity) {r : Output n} {args origin : Term n}
    (data : Procedure slot Δ (D.contextPages a table args r))
    (grade : Procedure slot Δ (Internal.lower
      (Restart.now D.k D.policy (packed D.fuel D.k a) r.time).grade .one))
    (both : Procedure slot Δ (.conj (Travel.mem args (Exit.neg r.target)) (Travel.mem args r.target)))
    (queued : Procedure slot Δ (.eq (D.qAt a r.time)
      (requestWord args r.proofs r.target r.journal r.shelf origin))) :
    Procedure slot Δ (D.contextReady a table origin args r) :=
  join gt data.conjLeft (join gt data.conjRight.conjRight
    (join gt grade (join gt both.conjLeft
      (join gt both.conjRight (Guarded.Return.supply gt queued)))))

def threeMembers (gt : 3 < slot.arity) (x y z : Term n) :
    let args := TreeScan.push x (TreeScan.push y (TreeScan.push z .zero))
    Procedure slot Δ (.conj (Travel.mem args y) (Travel.mem args x)) := by
  let A : Formula 3 :=
    let l := TreeScan.push (.var 0) (TreeScan.push (.var 1) (TreeScan.push (.var 2) .zero))
    .conj (Travel.mem l (.var 1)) (Travel.mem l (.var 0))
  have pr : Proof [] A := .conjIntro (memTail _ (memHead _ _)) (memHead _ _)
  have bound : Slot.formulaPeak A < 4 := by decide
  let σ := triple x y z
  have row : Procedure slot Δ (A.subst σ) := .fixed σ pr (Nat.lt_of_lt_of_le bound gt)
  simp only [A,Travel.mem,TreeScan.push,Term.subst_zero,Term.subst_one,Formula.subst,Term.subst_binary,Term.subst] at row
  exact row
end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
