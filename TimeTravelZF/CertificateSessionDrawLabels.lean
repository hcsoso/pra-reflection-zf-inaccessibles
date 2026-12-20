import TimeTravelZF.CertificateSessionCutRows

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace TagRun
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open TreeScan.Travel.Agreement.ProofTree.Depth
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels renaming stepCode → labelStep, next → taggedNext, labelAt → tagAt
variable {init : Program 1} {emit decide : Program 3} {x y l u : Term n}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming action → taggedAction, now → taggedNow, reg → taggedReg

open Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectZero)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Dynamic.Landing renaming ticket → tagTicket


open TagChoice (drawOrder)
open Deduction.Permanent.Merge History.Generate.Command

def singlePad (k : Nat) (σ : Fin 6 → Term n) :=
  let v := σ 0
  let s := σ 1
  let z := σ 2
  let l := σ 3
  let y := σ 4
  let labels := σ 5
  let src := Generate.decode v
  let dst := Generate.decode s
  Formula.imp (.eq z (drawOrder k v))
    (.imp (.eq dst.log (Target.savedPage src.log (Command.debit src.board)))
      (.imp (.eq l labels) (.imp (.eq (size labels) (size src.log))
        (.conj (.eq (BankTrace.RowAnchor.updated l v s z y) (padLabels labels 1))
          (.conj (.eq (size (padLabels labels 1)) (size dst.log))
            (.eq (size dst.log) (Ordinary.bump 1 (size src.log))))))))

def singleProof (k : Nat) (σ : Fin 6 → Term n) : Proof [] (singlePad k σ) := by
  let v := σ 0
  let s := σ 1
  let z := σ 2
  let l := σ 3
  let y := σ 4
  let labels := σ 5
  let src := Generate.decode v
  let dst := Generate.decode s
  let b := Command.debit src.board
  let Γ := [Formula.eq (size labels) (size src.log), Formula.eq l labels,
    Formula.eq dst.log (Target.savedPage src.log (Command.debit src.board)), Formula.eq z (drawOrder k v)]
  have len : Proof Γ (.eq (size labels) (size src.log)) := .logical (.premise .zero)
  have tape : Proof Γ (.eq l labels) := .logical (.premise (.succ .zero))
  have page : Proof Γ (.eq dst.log (Target.savedPage src.log (Command.debit src.board))) :=
    .logical (.premise (.succ (.succ .zero)))
  have cmd : Proof Γ (.eq z (drawOrder k v)) := .logical (.premise (.succ (.succ (.succ .zero))))
  have e := Target.appendSize (Δ := Γ) src.log b
  have clockEq := (mapOne Lists.size page).eqTrans e
  have padded := mapTwo Arithmetic.Program.Batch.extend (.refl (TreeScan.push .zero .zero)) tape
  refine .impIntro (.impIntro (.impIntro (.impIntro (.conjIntro ?_
    (.conjIntro ((Labels.padded 1 len).eqTrans clockEq.symmEq) clockEq)))))
  exact ((selectZero _ _ (leftField cmd)).eqTrans
    (selectZero _ _ (leftField (rightField cmd)))).eqTrans
      ((Labels.single l clockEq).eqTrans padded)

set_option linter.unusedSimpArgs false in
theorem singlePadSub (k : Nat) (σ : Fin 6 → Term n) :
    (singlePad k Term.var).subst σ = singlePad k σ := by
  simp only [singlePad,Formula.subst,updateSub,padLabels,Travel.snoc,TreeScan.push,Travel.size,
    Ordinary.bump,drawOrder,Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issueDraw,drawTicket,Command.label,Command.debit,Permanent.roof,Source.cell,Target.savedPage,
    Command.ticket,nine,parts,Command.charge,Command.pointer,companions,controls,Travel.pair,Generate.decode,
    History.header,fst,snd,Insertion.roofs,History.pairRow,History.seriesSubst,chargedBody,Target.body,Target.pair,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst]
  all_goals rfl

def singleAt (bound : Slot.formulaPeak (singlePad k Term.var) < slot.arity)
    (σ : Fin 6 → Term n) : Procedure slot Δ (singlePad k σ) := by
  rw [← singlePadSub]
  exact .fixed σ (singleProof k Term.var) bound

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
