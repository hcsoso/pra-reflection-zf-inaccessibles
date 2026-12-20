import TimeTravelZF.CertificateSessionGeometryRun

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
def picked (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  fst (snd (snd (snd (taggedSaved k init emit decide g i))))

def updateAt (k : Nat) (init : Program 1) (emit decide : Program 3) (i labels g : Term n) :=
  let pol := taggedPolicy k init emit decide
  BankTrace.RowAnchor.updated labels (reg k pol g i) (reg k pol g (.unary .succ i))
    (instruction k pol g i) (picked k init emit decide g i)

def advanceTags (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :
    let labels := tagTape k init emit decide g i
    ArithmeticRow Δ (.eq (tagTape k init emit decide g (.unary .succ i))
      (updateAt k init emit decide i labels g)) := by
  let pol := taggedPolicy k init emit decide
  let labels := tagTape k init emit decide g i
  let ys := triple i labels g
  let A : Term 3 := taggedNext k init emit decide (.var 0) (.var 1) (.var 2)
  have base : ArithmeticRow Δ (.eq (tagTape k init emit decide g (.unary .succ i))
      (.app (Inputs.Test.term A) ys)) :=
    ⟨recStep i g (firstTags k pol) (labelStep k init emit decide),fun _ _ => trivial⟩
  have small : ArithmeticRow.narrow A := by
    simp only [A,taggedNext,tagAt,taggedRun,
      Prefix.tags,Prefix.table,blanks,Labels.extend,padLabels,Travel.snoc,TreeScan.push,
      Labels.safeLabel,Script.Scan.tl,tagTerm,Term.numeral,taggedSaved,taggedAction,taggedNow,taggedReg,
      Generate.decode,Travel.size,fst,snd,Term.unary,Term.binary,Term.ternary,Term.zero,
      ArithmeticRow.narrow,Fin.forall_fin_succ,Fin.forall_fin_zero,Fin.cases_zero,
      Fin.cases_succ, and_true, true_and]
    all_goals simp only [Nat.le_refl, Nat.zero_le, show 1 ≤ 3 by decide, show 2 ≤ 3 by decide, and_self]
  have h := ArithmeticRow.shallowEval (Δ := Δ) ys A small
  have e : A.subst ys = taggedNext k init emit decide i labels g := by
    simp only [A,taggedNext,tagAt,taggedRun,
      Prefix.tags,Prefix.table,blanks,Labels.extend,padLabels,Travel.snoc,TreeScan.push,
      Labels.safeLabel,Script.Scan.tl,tagTerm,Term.numeral,taggedSaved,taggedAction,taggedNow,taggedReg,
      Generate.decode,Travel.size,fst,snd,Term.subst_unary,Term.subst_binary,
      Term.subst_ternary,Term.subst_zero,Term.subst]
    all_goals rfl
  rw [e] at h
  exact base.eqTrans h

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
