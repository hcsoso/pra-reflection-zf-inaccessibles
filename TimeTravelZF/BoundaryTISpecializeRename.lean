import TimeTravelZF.BoundaryTISpecializeFormula
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open TreeScan.Witness
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Quoted (numberBody)

def rename {op : Program 2} {c j l m : Nat} {σ : Nat → Nat}
    (h : Separate.Change op c j l m σ) (xs : List (Term n)) (d : Nat) (A : F) :
    Moves Δ op c j (formula xs d A) (formula xs d (A.rename σ)) := by
  intro r key room lev dat
  match A with
  | .eq x y =>
    exact (Rename.Target.atPair op 0 (by decide) _ _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (slotAt (h.index x) lev dat)
        (slotAt (h.index y) lev dat)))
  | .mem x y =>
    exact (Rename.Target.atPair op 1 (by decide) _ _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (slotAt (h.index x) lev dat)
        (slotAt (h.index y) lev dat)))
  | .prec x y =>
    exact (Rename.Target.atPair op 2 (by decide) _ _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (slotAt (h.index x) lev dat)
        (slotAt (h.index y) lev dat)))
  | .roof x =>
    exact (Rename.Target.atRoof op _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (slotAt (h.index x) lev dat))
  | .bank x =>
    exact (Rename.Target.atBank op _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (slotAt (h.index x) lev dat))
  | .row a x =>
    exact (Rename.Target.atRow op (term xs d a) _ r key).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (slotAt (h.index x) lev dat)))
  | .numEq a b => exact Rename.Target.atNumEq op _ r key
  | .lt a b => exact Rename.Target.atLt op _ r key
  | .neg A => exact Witness.neg (rename h xs d A) room lev dat
  | .conj A B => exact Witness.conj (rename h xs d A) (rename h xs d B) room lev dat
  | .ex A => exact Witness.ex (rename h.below xs d A) room lev dat
  | .exN A =>
    exact (numberBody op (formula xs (d+1) A) r key room.fits).eqTrans
      (mapTwo .nodeCode (.refl _)
        (rename h xs (d+1) A (room.below (bodySmaller _ _)) lev dat))
termination_by structural A

def inst (xs : List (Term n)) (A : F) (x : Nat) :
    Proof Δ (.eq (Inst.result (formula xs 0 A) (.numeral x)) (formula xs 0 (A.inst x))) :=
  Witness.renamed (rename (Separate.opening 0 x) xs 0 A)

def lift (xs : List (Term n)) (A : F) :
    Proof Δ (.eq (.unary Commute.targetLift (formula xs 0 A)) (formula xs 0 A.lift)) :=
  TreeScan.Witness.lifted (rename (Separate.lifting 0) xs 0 A)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
