import TimeTravelZF.CertificateSessionMinimumContextLeastRule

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
open PRA Specialize TreeScan TreeScan.Travel.Grid Stopping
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


def roofsLaw (_k : Nat) (σ : Fin 6 → Term n) :=
  Formula.imp (.eq (σ 3) (Batch.Mixed.requestRoofs (σ 0)))
    (.eq (BankTrace.RowAnchor.updated (σ 4) (σ 1) (σ 2) (σ 3) (σ 5))
      (Labels.blanks (σ 4) (.unary .succ (.unary .succ (σ 0)))))

def roofsProof (k : Nat) (σ : Fin 6 → Term n) : Proof [] (roofsLaw k σ) := by
  let Γ := [Formula.eq (σ 3) (Batch.Mixed.requestRoofs (σ 0))]
  have cmd : Proof Γ (.eq (σ 3) (Batch.Mixed.requestRoofs (σ 0))) := .logical (.premise .zero)
  have tag := leftField cmd
  have nextTag := (mapOne .pred tag).eqTrans (predSucc .one)
  have len := mapOne .succ (mapOne .succ (rightField cmd))
  exact .impIntro ((mapThree .ifZero tag (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapThree .ifZero nextTag (.refl _)
      (mapTwo (.recNat (.proj 0) padStep) len (.refl (σ 4)))).eqTrans (succBranch _ _ _))))

theorem roofsSub (k : Nat) (σ : Fin 6 → Term n) :
    (roofsLaw k Term.var).subst σ = roofsLaw k σ := by
  simp only [roofsLaw,Formula.subst,updateSub,Batch.Mixed.requestRoofs,Labels.blanks,
    Travel.pair,Term.subst_binary,Term.subst_one,Term.subst_unary,Term.subst]

def advanceRoofs (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (roofsLaw k Term.var) < slot.arity)
    (act : Procedure slot Δ (.eq (instruction k (taggedPolicy k init emit decide) g idx)
      (Batch.Mixed.requestRoofs x)))
    (prev : Procedure slot Δ (.eq (tagTape k init emit decide g idx) u)) :
    Procedure slot Δ (.eq (tagTape k init emit decide g (.unary .succ idx))
      (Labels.blanks u (.unary .succ (.unary .succ x)))) := by
  let p := taggedPolicy k init emit decide
  let v := reg k p g idx
  let s := reg k p g (.unary .succ idx)
  let z := instruction k p g idx
  let l := tagTape k init emit decide g idx
  let y := picked k init emit decide g idx
  let σ : Fin 6 → Term n := Fin.cases x (Fin.cases v (Fin.cases s (triple z l y)))
  have law : Procedure slot Δ (roofsLaw k σ) := by
    rw [← roofsSub]
    exact .fixed σ (roofsProof k Term.var) bound
  exact .chainEq gt (.small gt (advanceTags k init emit decide g idx))
    (.chainEq gt (law.impElim act) (.binary gt _ (.small gt (.refl _)) prev))

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
