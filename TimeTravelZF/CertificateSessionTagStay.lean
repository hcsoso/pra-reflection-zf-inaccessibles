import TimeTravelZF.CertificateSessionReplyLaw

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
set_option maxHeartbeats 800000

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

def sameLaw (k : Nat) (σ : Fin 7 → Term n) :=
  let g := σ 0
  let t := σ 1
  let v := σ 2
  let s := σ 3
  let z := σ 4
  let l := σ 5
  let y := σ 6
  Formula.imp (.eq z (tagTicket k g v t))
    (.imp (.eq (Generate.decode s).log (Generate.decode v).log)
      (.eq (BankTrace.RowAnchor.updated l v s z y) l))

def sameProof (k : Nat) (σ : Fin 7 → Term n) : Proof [] (sameLaw k σ) := by
  let g := σ 0
  let t := σ 1
  let v := σ 2
  let s := σ 3
  let z := σ 4
  let l := σ 5
  let y := σ 6
  let Γ := [Formula.eq (Generate.decode s).log (Generate.decode v).log,
    Formula.eq z (tagTicket k g v t)]
  have act : Proof Γ (.eq z (tagTicket k g v t)) := .logical (.premise (.succ .zero))
  have page : Proof Γ (.eq (Generate.decode s).log (Generate.decode v).log) :=
    .logical (.premise .zero)
  have cmd := act.eqTrans (Dynamic.Landing.read k g v t)
  exact .impIntro (.impIntro (((selectZero _ _ (leftField cmd)).eqTrans
    (selectZero _ _ (leftField (rightField cmd)))).eqTrans
      (Labels.fixed l (mapOne Lists.size page))))

theorem sameSub (k : Nat) (σ : Fin 7 → Term n) :
    (sameLaw k Term.var).subst σ = sameLaw k σ := by
  simp only [sameLaw,Formula.subst,updateSub,tagTicket,clock,clauses,papers,localData,Dynamic.Landing.callForm,
    Generate.decode,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst,numberSubst]
  all_goals rfl

def stay (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (sameLaw k Term.var) < slot.arity)
    (act : Procedure slot Δ (.eq (instruction k (taggedPolicy k init emit decide) g idx)
      (tagTicket k g (reg k (taggedPolicy k init emit decide) g idx) x)))
    (page : Procedure slot Δ (.eq
      (Generate.decode (reg k (taggedPolicy k init emit decide) g (.unary .succ idx))).log
      (Generate.decode (reg k (taggedPolicy k init emit decide) g idx)).log)) :
    Procedure slot Δ (.eq (tagTape k init emit decide g (.unary .succ idx))
      (tagTape k init emit decide g idx)) := by
  let p := taggedPolicy k init emit decide
  let v := reg k p g idx
  let s := reg k p g (.unary .succ idx)
  let z := instruction k p g idx
  let l := tagTape k init emit decide g idx
  let y := picked k init emit decide g idx
  let σ : Fin 7 → Term n := Fin.cases g (Fin.cases x (Fin.cases v (Fin.cases s (triple z l y))))
  have law : Procedure slot Δ (sameLaw k σ) := by
    rw [← sameSub]
    exact .fixed σ (sameProof k Term.var) bound
  exact .chainEq gt (.small gt (advanceTags k init emit decide g idx))
    ((law.impElim act).impElim page)

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
