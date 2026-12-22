import TimeTravelZF.CertificateSessionRegularMatchLaw
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyPoint

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.PairMode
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
open Transfer.Dest Annotation Cert.Vault.Special
open Support.Check (rep)

def result (right : Bool) (k : Nat) (g s t : Term n) :=
  let dst := Generate.decode s
  let N := (header g).budget
  let z := keyAt t
  let w := Annotation.frame (note z)
  let view := snapshot k dst.log dst.board
  Formula.conj (Safe.insertion right N view (snd (papers t)) (note z) (refAt (fst z)))
    (Travel.slot (dots view) (rep w) (Support.point N (rep w) (Exit.key w) .zero))

def insertion (right : Bool) (rows : Proof Δ (FifthMode.rowsAt k N table p b t))
    (deny : Proof Δ (FifthMode.denied t))
    (pages : Proof Δ (FifthMode.pagesAt k N (Generate.decode s).log (Generate.decode s).board t))
    (no : Proof Δ (skipped t)) (tag : Proof Δ (modeAt (if right then 4 else 3) t))
    (site : Proof Δ (RegularMatch.selected k t)) :
    let dst := Generate.decode s
    let z := keyAt t
    Proof Δ (Safe.insertion right N (snapshot k dst.log dst.board) (snd (papers t)) (note z) (refAt (fst z))) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  have zero := Proof.conjLeft tag
  have test := Proof.conjRight tag
  have routes := oldRoute baseline pages hit zero site (exclude k _ zero no)
  cases right
  · refine dispatchLow baseline routes ?_ ?_ (fun _ => .logical (.premise .zero)) ?_ ?_
    · intro h
      exact .absurd (.impElim (Anchor.distinct 3 1 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
    · intro h
      exact .absurd (.impElim (Anchor.distinct 3 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
    · intro h
      exact .absurd (.impElim (Anchor.distinct 3 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
    · intro h
      exact .absurd (.impElim (Anchor.distinct 3 5 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · refine dispatchLow baseline routes ?_ ?_ ?_ (fun _ => .logical (.premise .zero)) ?_
    · intro h
      exact .absurd (.impElim (Anchor.distinct 4 1 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
    · intro h
      exact .absurd (.impElim (Anchor.distinct 4 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
    · intro h
      exact .absurd (.impElim (Anchor.distinct 4 3 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
    · intro h
      exact .absurd (.impElim (Anchor.distinct 4 5 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))

def read (right : Bool) (rows : Proof Δ (FifthMode.rowsAt k (header g).budget table
      (Generate.decode v).log (Generate.decode v).board t))
    (deny : Proof Δ (FifthMode.denied t))
    (pages : Proof Δ (FifthMode.pagesAt k (header g).budget
      (Generate.decode s).log (Generate.decode s).board t))
    (no : Proof Δ (skipped t)) (tag : Proof Δ (modeAt (if right then 4 else 3) t))
    (site : Proof Δ (RegularMatch.selected k t))
    (step : Proof Δ (.conj (secure k g s) (tripArrived k g v s t))) :
    Proof Δ (result right k g s t) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let z := keyAt t
  let u := Shelf.saved z
  let w := note z
  let q := ChoiceBatch.pasteData (header g).budget (markDot w) (Annotation.origin w)
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)
  have safe := insertion (s := s) right rows deny pages no tag site
  have old := Proof.conjRight (Shelf.fromContext rows deny)
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have id := Proof.conjLeft (Selected.identifyPage (src := src) (Proof.conjLeft page)
    (Proof.conjLeft (Proof.conjRight page)))
  have demand := Proof.conjLeft (Proof.conjRight (Proof.conjRight safe))
  have saved := Proof.conjLeft demand
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight saved)))
  have ds : Proof Δ (.eq (dots (snapshot k dst.log u)) (fst (Annotation.page w))) :=
    (Prefix.Check.dotsEq _ _ _).eqTrans
      ((pairFields.left _ _).symmEq.eqTrans (mapOne .leftCode id.symmEq))
  have point := Saved.dotSlot src.board q ((mapTwo Lists.lookup ds (.refl _)).eqTrans (Proof.conjLeft data))
  have out := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have eq := Paste.viewEq k (Proof.refl dst.log) out
  exact .conjIntro safe ((mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode eq)) (.refl _)).eqTrans point)
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.PairMode
