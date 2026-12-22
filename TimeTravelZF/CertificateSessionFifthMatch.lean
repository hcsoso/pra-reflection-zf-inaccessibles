import TimeTravelZF.CertificateSessionRegularMatchLaw
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyPoint

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.FifthMatch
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

def result (k : Nat) (g s t : Term n) :=
  let dst := Generate.decode s
  let N := (header g).budget
  let z := keyAt t
  Safe.collection N (snapshot k dst.log dst.board) (note z) (refAt (fst z))

def insertion (rows : Proof Δ (FifthMode.rowsAt k N table p b t))
    (deny : Proof Δ (FifthMode.denied t))
    (pages : Proof Δ (FifthMode.pagesAt k N (Generate.decode s).log (Generate.decode s).board t))
    (no : Proof Δ (skipped t)) (tag : Proof Δ (modeAt 5 t))
    (site : Proof Δ (RegularMatch.selected k t)) :
    let dst := Generate.decode s
    let z := keyAt t
    Proof Δ (Safe.collection N (snapshot k dst.log dst.board) (note z) (refAt (fst z))) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  have zero := Proof.conjLeft tag
  have test := Proof.conjRight tag
  have routes := oldRoute baseline pages hit zero site (exclude k _ zero no)
  refine dispatchLow baseline routes ?_ ?_ ?_ ?_ (fun _ => .logical (.premise .zero))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 1 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 3 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 5 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
set_option pp.maxSteps 160
def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  Formula.imp (FifthMode.rowsAt k N table src.log src.board t)
    (.imp (FifthMode.denied t)
    (.imp (FifthMode.pagesAt k N dst.log dst.board t)
    (.imp (skipped t)
    (.imp (modeAt 5 t)
    (.imp (RegularMatch.selected k t)
      (result k g s t))))))

def proof (k : Nat) : Proof [] (law k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (?_))))))
  exact insertion (k := k) (N := (header (.var 0 : Term 5)).budget) (p := (Generate.decode (.var 1 : Term 5)).log) (b := (Generate.decode (.var 1 : Term 5)).board) (s := .var 2) (table := .var 3) (t := .var 4)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem lawSub (k : Nat) (σ : Fin 5 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,modeSubst,RegularMatch.skipSub,Term.subst]
  (subst_formulas FifthMode.rowsAt FifthMode.denied FifthMode.pagesAt result RegularMatch.selected)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.FifthMatch
