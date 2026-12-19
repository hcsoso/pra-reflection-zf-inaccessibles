import TimeTravelZF.BoundaryTIReaderGrow
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Reader
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open TreeScan.Travel.Agreement
open Literal (rep stepPair successorBody)
open Aux.Rows (vacant represents)
variable {q : Program 3} {i d g r : Term n}

open Script.Counter.Evaluation.Conflict (recursor baseEq stepEq)
variable {m : Nat}

theorem subFrame (σ : Fin n → Term m) (i : Term n) :
    (frame i).subst σ = frame (i.subst σ) := by
  simp only [frame,deniedCtx,rep,Literal.numeral,tagTerm,TreeScan.push,joinCode,val,value,
    recursor,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst]

theorem subGrow (σ : Fin n → Term m) (i r : Term n) :
    (grow i r).subst σ = grow (i.subst σ) (r.subst σ) := by
  simp only [grow,branch,leftTree,rightTree,lifted,opened,raised,follow,unaryCell,cutCell,
    Stock.cellTerm,subFrame,deniedCtx,imageOf,rep,Literal.numeral,tagTerm,TreeScan.push,
    joinCode,val,value,recursor,Term.subst_binary,Term.subst_unary,Term.subst_ternary,
    Term.subst_zero,Term.subst_one,numberSubst]

theorem subZeroTree (σ : Fin n → Term m) :
    (zeroTree (n := n)).subst σ = zeroTree := by
  simp only [zeroTree,Book.insert,baseChild,Literal.objectCell,Literal.objectContext,
    Inst.expanded,Inst.keyTerm,TreeScan.terminal,ClosedUse.cell,ClosedUse.raw,ClosedUse.form,
    lowered,unaryCell,cutCell,clashCell,Stock.cellTerm,subFrame,Literal.formulaSubst,
    deniedCtx,tagTerm,TreeScan.push,joinCode,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,numberSubst]

def script (i : Term n) := recursor zeroTree (grow (.var 0) (.var 1)) i

def scriptZero : Proof Δ (.eq (script .zero) zeroTree) := by
  have h := baseEq (Δ := Δ) zeroTree (grow (.var 0) (.var 1))
  rw [subZeroTree] at h
  exact h

def scriptSucc (i : Term n) : Proof Δ (.eq (script (.unary .succ i)) (grow i (script i))) := by
  have h := stepEq (Δ := Δ) zeroTree (grow (.var 0) (.var 1)) i
  rw [subGrow] at h
  exact h

end TimeTravelZF.Inaccessible.Induction.Transfer.Reader
