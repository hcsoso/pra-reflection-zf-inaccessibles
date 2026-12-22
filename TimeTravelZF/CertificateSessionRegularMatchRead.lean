import TimeTravelZF.CertificateSessionOfferChoice
import TimeTravelZF.CertificateSessionPermitChallengeRead
import TimeTravelZF.CertificateSessionFifthMode

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Depth.Ledger
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode (baseline)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming legacy → oldRoute, choice → rowChoice, previous → oldPrevious, direct → oldDirect
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming dispatch → dispatchLow
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

def kind (t : Term n) :=
  Transfer.Dest.regular (note (keyAt t)) (refAt (fst (keyAt t)))

def selected (k : Nat) (t : Term n) :=
  rowChoice baseline k (note (keyAt t)) (refAt (fst (keyAt t)))

/-- The packed catalogue need not agree with the original one.
    Discharge its minimum branch by the mode test. -/
def regular (rows : Proof Δ (FifthMode.rowsAt k N table p b t))
    (deny : Proof Δ (FifthMode.denied t))
    (pages : Proof Δ (FifthMode.pagesAt k N p b t))
    (no : Proof Δ (skipped t)) (tag : Proof Δ (modeAt 1 t))
    (site : Proof Δ (selected k t)) : Proof Δ (kind t) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  have zero := Proof.conjLeft tag
  have test := Proof.conjRight tag
  have routes := oldRoute baseline pages hit zero site (exclude k _ zero no)
  refine dispatchLow baseline routes (fun _ => .logical (.premise .zero)) ?_ ?_ ?_ ?_
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 3 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 5 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))

def pin (rows : Proof Δ (FifthMode.rowsAt k (header g).budget table
      (Generate.decode v).log (Generate.decode v).board t))
    (deny : Proof Δ (FifthMode.denied t))
    (step : Proof Δ (.conj (secure k g s) (tripArrived k g v s t)))
    (reg : Proof Δ (kind t)) :
    Proof Δ (.eq (Command.pointer (Generate.decode s).board)
      (.unary .succ (Seal.Regular.Gate.secondRep (Annotation.frame (note (keyAt t)))))) := by
  have old := Proof.conjRight (Shelf.fromContext rows deny)
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have page := Proof.conjLeft (Selected.identifyPage (src := Generate.decode v)
    (Proof.conjLeft info) (Proof.conjLeft (Proof.conjRight info)))
  have saved := (mapOne .rightCode ((mapOne .rightCode page).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  have key := Proof.conjRight (Proof.conjRight (Proof.conjRight reg))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  exact (mapOne .rightCode (ctl.eqTrans (saved.symmEq.eqTrans key))).eqTrans (pairFields.right _ _)

def result (k : Nat) (g s t : Term n) :=
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  Formula.conj (kind t)
    (Service.Regular.descent k (header g).budget (snd (papers t)) args certs F (Generate.decode s))

def read (rows : Proof Δ (FifthMode.rowsAt k (header g).budget table
      (Generate.decode v).log (Generate.decode v).board t))
    (deny : Proof Δ (FifthMode.denied t))
    (pages : Proof Δ (FifthMode.pagesAt k (header g).budget
      (Generate.decode v).log (Generate.decode v).board t))
    (no : Proof Δ (skipped t)) (tag : Proof Δ (modeAt 1 t)) (site : Proof Δ (selected k t))
    (step : Proof Δ (.conj (secure k g s) (tripArrived k g v s t)))
    (items : Proof Δ (itemOutput k g s table t)) :
    Proof Δ (result k g s t) := by
  let dst := Generate.decode s
  let z := keyAt t
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let N := (History.header g).budget
  have reg := regular rows deny pages no tag site
  have pointer := pin rows deny step reg
  have head := ChallengeRead.headCertified (k := k) (N := N) (table := table) (p := dst.log) (b := dst.board)
      (log := fst (papers t)) (labels := snd (papers t)) (tape := fst (localData t))
      (w := Shelf.target args certs F) (f := Shelf.source z) (ctx := savedCtx z)
      (x := valueAt k N args certs F) (xs := savedXs z)
      (c := Shelf.returnedTree k N args certs F) (cs := savedTrees (snd (snd (localData t))) z)
      items (ChallengeRead.ownerAt .zero (Shelf.target args certs F) (Shelf.source z) (valueAt k N args certs F)
        (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F)
  have reply := Service.Regular.read (k := k) (N := N) (dst := dst) (table := table)
    (log := fst (papers t)) (bound := size (fst (papers t))) (labels := snd (papers t))
    (args := args) (certs := certs) (f := F) (.conjIntro (.conjLeft head) (.conjLeft (.conjRight head))) reg
  have allow := Service.Regular.permission pointer (Proof.conjLeft (Proof.conjRight reply))
  exact .conjIntro reg (.conjIntro reply (.conjIntro pointer
    (.conjIntro allow (Frame.descend _ _ allow))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
