import TimeTravelZF.CertificateSessionPairModeRead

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
set_option pp.maxSteps 160
def law (right : Bool) (k : Nat) (σ : Fin 5 → Term n) :=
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
    (.imp (modeAt (if right then 4 else 3) t)
    (.imp (RegularMatch.selected k t)
    (.imp (.conj (secure k g s) (tripArrived k g v s t))
      (result right k g s t)))))))

def proof (right : Bool) (k : Nat) : Proof [] (law right k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (?_)))))))
  exact read right (k := k) (g := .var 0) (v := .var 1) (s := .var 2) (table := .var 3) (t := .var 4)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem lawSub (right : Bool) (k : Nat) (σ : Fin 5 → Term n) :
    (law right k Term.var).subst σ = law right k σ := by
  simp only [law,Formula.subst,secureSub,modeSubst,RegularMatch.skipSub,Term.subst]
  have h := Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing.lawSub k σ
  simp only [Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing.law,Formula.subst] at h
  have e := (Formula.imp.inj (Formula.conj.inj (Formula.imp.inj h).2).2).2
  rw [e]
  (subst_formulas FifthMode.rowsAt FifthMode.denied FifthMode.pagesAt result RegularMatch.selected)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst]
  all_goals cases right <;> simp only [Bool.false_eq_true, ↓reduceIte,Term.subst_binary,Term.subst_unary,
    History.numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2} {right : Bool}
    (bound : Slot.formulaPeak (law right k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (law right k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof right k) bound
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.PairMode
