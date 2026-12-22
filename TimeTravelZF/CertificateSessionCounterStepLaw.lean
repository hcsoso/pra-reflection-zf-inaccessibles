import TimeTravelZF.CertificateSessionCounterStepRoute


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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (waiting)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → readMode, modeCode → modeProgram, modeEq → modeRead
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
variable {d : Nat}


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket roofEq)
open Travel.Agreement
open Travel.Agreement.ProofTree.Depth.Ledger.Facts (pt)
open Replay Replay.SetReply Replay.SetReply.Ticket

open Inputs Inputs.Archive Inputs.Archive.Links
open Travel.Agreement.Track.Batch (refAt)
variable {raw admission : Program 1}

open Deduction Deduction.Permanent Deduction.Permanent.Merge
open Launch Launch.BankSeed Launch.BankSeed.Numerals
open Collect.CounterReturn

def counterPacket (u t : Term n) :=
  taggedWord 18 (Travel.pair (Travel.pair u .zero) (offer u t))

def counterTravel (k : Nat) (v u t : Term n) :=
  let w := ProofTree.Context.resume (note (callKey t))
  let s := width k (debit (Generate.decode u).board)
  let mid := Generate.decode v
  Batch.Mixed.original (issueTravel k mid.log mid.board
    (Sequence.Journey.addr (Collect.CounterReturn.prior w) (rep w) s (Collect.CounterReturn.prior w)) .one)

def counterLaw (k : Nat) (i v y u g t : Term n) :=
  let x := counterPacket u t
  Formula.imp (modeAt 9 t)
    (.conj (.eq (.ternary (Cross.Driver.emitTripAt k) i (Travel.pair v x) g)
      (counterTravel k v u t))
      (.eq (.ternary (Next.reply k) (Travel.pair i v) (Travel.pair y x) g)
        ((Next.blueprint k).subst (directReplyValues u g t))))

def counterSchema (k : Nat) : Formula 6 :=
  counterLaw k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def counterProof (k : Nat) : Proof [] (counterSchema k) := by
  let i : Term 6 := .var 0
  let v : Term 6 := .var 1
  let y : Term 6 := .var 2
  let u : Term 6 := .var 3
  let g : Term 6 := .var 4
  let t : Term 6 := .var 5
  let args := fst (fst (clauses t))
  let cs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  let origin := originAt t
  let q := offer u t
  unfold counterSchema counterLaw directReplyValues
  rw [Next.substitute]
  refine .impIntro (.conjIntro (tripEq k i v g u args cs f log shelf origin) ?_)
  have tag : Proof [modeAt 9 t] (modeAt 9 t) := .logical (.premise .zero)
  have mode : Proof [modeAt 9 t] (.eq (.unary modeProgram q) (.numeral 9)) :=
    (selectorProof u t).eqTrans (Proof.conjRight tag)
  rw [← Cross.Vault.Outer.SetBirth.Loaded.Permit.plug] at mode
  have hit := (Next.selectEq (Travel.pair i v) y u q g).eqTrans
    ((Test.correct _ (QuantifierFree.eq _ _)).give mode)
  exact Orient.selectYes hit (Next.execute k (Travel.pair i v) u y g args cs f log shelf origin)

private theorem composeCounter {m h : Nat} (r : Term m) (τ : Fin m → Term h)
    (σ : Fin h → Term n) :
    (r.subst τ).subst σ = r.subst (fun i ↦ (τ i).subst σ) := by
  induction r with
  | var => rfl
  | app f args ih => exact congrArg (Term.app f) (funext ih)

set_option linter.unusedSimpArgs false in
theorem counterSub (k : Nat) (σ : Fin 6 → Term n) :
    (counterSchema k).subst σ = counterLaw k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) := by
  simp only [counterSchema,counterLaw,Formula.subst,modeSubst,Term.subst_ternary,composeCounter,directReplyValuesSub]
  simp only [counterPacket,offer,taggedWord,originAt,Landing.callForm,clauses,papers,localData,
    counterTravel,ProofTree.Context.resume,callKey,selectedKey,note,Travel.Agreement.Track.Batch.noteAt,refAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Exit.branch,Exit.neg,TreeScan.push,
    Annotation.counter,Annotation.frame,tagTerm,pt,Env.get,Env.obj,Script.Scan.hd,Script.Scan.tl,rep,Collect.CounterReturn.prior,
    Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issueTravel,travelTicket,Command.ticket,
    nine,Command.atDot,Command.atIndex,Return.tick,Return.history,Sequence.Journey.addr,
    Permanent.width,debit,parts,companions,charge,Command.pointer,controls,chargedBody,Target.body,Target.pair,
    Generate.decode,Travel.pair,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_ternary,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
