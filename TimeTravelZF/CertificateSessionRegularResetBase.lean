import TimeTravelZF.CertificateSessionRegularMatch
import TimeTravelZF.CertificateSessionIndexedPair

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedReset
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals
open Arithmetic.Certificate.Parameter
variable {n k : Nat} {Δ : List (Formula n)} {g v s x : Term n}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option pp.maxSteps 240

def order (v x : Term n) :=
  Batch.Mixed.original (issueReset (Generate.decode v).board x)

def result (k : Nat) (g v s x : Term n) :=
  let src := Generate.decode v
  let dst := Generate.decode s
  Formula.conj (.eq dst.log src.log)
    (.conj (.eq dst.board (Frame.refilled (header g).budget src.board x))
    (.conj (.eq dst.grade src.grade) (.eq dst.tape (addMove k src.tape .descend x))))

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedReset

namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

def refreshed (k : Nat) (g v s table t : Term n) :=
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let z := selectedKey args certs F
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate k g args certs F
  let m := Service.Regular.Refill.payload k g args certs F
  let N := (header g).budget
  let dst := Generate.decode s
  let log := fst (papers t)
  let labels := snd (papers t)
  let shelf := snd (snd (localData t))
  Formula.conj (IndexedReset.result k g v s y)
    (.conj (IndexedPair.ready k s .zero)
    (.conj (Service.Regular.Refill.renewal k N labels y X m dst)
      (Service.Regular.Refill.prepared k N table log labels shelf z y m dst)))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
