import TimeTravelZF.CertificateSessionRegularItemsProof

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
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270


def rowsLaw (k : Nat) (σ : Fin 6 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let u := σ 3
  let table := σ 4
  let t := σ 5
  Formula.imp (itemOutput k g v table t)
    (.imp (result k g v t)
    (.imp (refreshed k g v s table t)
    (.imp (Internal.lower (header g).budget (.unary .succ .one))
    (.imp (IndexedPair.result k g s u .zero)
    (.imp (rowData k g s u table t false)
      (rowData k g s u table t true))))))

def rowsProof (k : Nat) : Proof [] (rowsLaw k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  exact installRows (k := k) (g := .var 0) (v := .var 1) (s := .var 2)
    (u := .var 3) (table := .var 4) (t := .var 5)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem rowsSub (k : Nat) (σ : Fin 6 → Term n) :
    (rowsLaw k Term.var).subst σ = rowsLaw k σ := by
  simp only [rowsLaw,Formula.subst,outputSub,Term.subst,rowData,Bool.false_eq_true,ite_false,ite_true]
  (subst_formulas result refreshed IndexedPair.result Internal.lower Service.Regular.Refill.argument Service.Regular.Refill.witness Cutting.extended Cutting.value Cutting.cert ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned Vault.checked)
  all_goals simp only [Series.stage,Series.flag,Series.tapeAt,Series.batchAt,Permanent.roof,roofLabel,Target.board,Permanent.tag,chargedBody,
    Target.body,Target.pair,parts,companions,Command.charge,Command.pointer,controls,afterBirth,enlarged,Permanent.glue,Permanent.arrows,Target.savedPage,Travel.pair,Action.tag,Source.cell,addMove,
    Generate.decode,History.header,History.seriesSubst,TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.padLabels,Travel.snoc,TreeScan.push,Travel.size,fst,snd,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

def rowsAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Slot.formulaPeak (rowsLaw k Term.var) < S.arity)
    (σ : Fin 6 → Term n) : Procedure S Δ (rowsLaw k σ) := by
  rw [← rowsSub]
  exact .fixed σ (rowsProof k) bound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch