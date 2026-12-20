import TimeTravelZF.CertificateSessionPulseStep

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


open TagChoice (pairOrder)
open Deduction.Permanent.Merge History.Generate.Command

def padding (k : Nat) (σ : Fin 7 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let z := σ 3
  let l := σ 4
  let y := σ 5
  let labels := σ 6
  let src := Generate.decode v
  let dst := Generate.decode s
  Formula.imp (.eq z (pairOrder v))
    (.imp (.eq dst.log (Insertion.roofs k (History.header g) src).log)
      (.imp (.eq l labels) (.imp (.eq (size labels) (size src.log))
        (.conj (.eq (BankTrace.RowAnchor.updated l v s z y) (padLabels labels 2))
          (.conj (.eq (size (padLabels labels 2)) (size dst.log))
            (.eq (size dst.log) (Ordinary.bump 2 (size src.log))))))))

def padProof (k : Nat) (σ : Fin 7 → Term n) : Proof [] (padding k σ) := by
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let z := σ 3
  let l := σ 4
  let y := σ 5
  let labels := σ 6
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (History.header g).budget
  let b := Command.debit src.board
  let Γ := [Formula.eq (size labels) (size src.log), Formula.eq l labels,
    Formula.eq dst.log (Insertion.roofs k (History.header g) src).log, Formula.eq z (pairOrder v)]
  have len : Proof Γ (.eq (size labels) (size src.log)) := .logical (.premise .zero)
  have tape : Proof Γ (.eq l labels) := .logical (.premise (.succ .zero))
  have page : Proof Γ (.eq dst.log (Insertion.roofs k (History.header g) src).log) :=
    .logical (.premise (.succ (.succ .zero)))
  have cmd : Proof Γ (.eq z (pairOrder v)) := .logical (.premise (.succ (.succ (.succ .zero))))
  have e := Target.appendSize (Δ := Γ) src.log b
  have f := (Target.appendSize (Series.logAt k N src.log b .zero 1)
    (Series.body k N src.log b .zero 1)).eqTrans (mapOne .succ e)
  have clockEq := (mapOne Lists.size page).eqTrans f
  have padded := mapTwo Arithmetic.Program.Batch.extend (.refl (TreeScan.push .zero .zero))
    (mapTwo Arithmetic.Program.Batch.extend (.refl (TreeScan.push .zero .zero)) tape)
  refine .impIntro (.impIntro (.impIntro (.impIntro (.conjIntro ?_
    (.conjIntro ((Labels.padded 2 len).eqTrans clockEq.symmEq) clockEq)))))
  exact ((selectZero _ _ (leftField cmd)).eqTrans
    (selectZero _ _ (leftField (rightField cmd)))).eqTrans
      ((Labels.double l clockEq).eqTrans padded)

set_option linter.unusedSimpArgs false in
theorem paddingSub (k : Nat) (σ : Fin 7 → Term n) :
    (padding k Term.var).subst σ = padding k σ := by
  simp only [padding,Formula.subst,updateSub,padLabels,Travel.snoc,TreeScan.push,Travel.size,
    Ordinary.bump,pairOrder,Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issuePair,
    Command.ticket,nine,parts,charge,Command.pointer,companions,controls,Travel.pair,Generate.decode,
    History.header,fst,snd,Insertion.roofs,History.pairRow,History.seriesSubst,chargedBody,Target.body,Target.pair,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst]
  all_goals rfl

def padAt (bound : Slot.formulaPeak (padding k Term.var) < slot.arity)
    (σ : Fin 7 → Term n) : Procedure slot Δ (padding k σ) := by
  rw [← paddingSub]
  exact .fixed σ (padProof k Term.var) bound

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
