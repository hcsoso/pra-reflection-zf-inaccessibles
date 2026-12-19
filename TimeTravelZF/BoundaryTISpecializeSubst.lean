import TimeTravelZF.BoundaryTISpecializeEqual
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

variable {m : Nat}

theorem plugSubst (σ : Fin n → Term m) (d : Nat) (xs : List (Term n)) (j : Nat) :
    (plug xs d j).subst σ = plug (xs.map (Term.subst σ)) d j := by
  unfold plug
  split
  · simp only [val,Term.subst_binary,Term.subst_zero]
  simp only [argument,List.getElem?_map,List.length_map]
  cases xs[j-d]? <;> simp [val,numeral,Term.subst_binary,Term.subst_zero,Term.subst_unary]

theorem termSubst (σ : Fin n → Term m) (d : Nat) (xs : List (Term n)) (a : Num) :
    (term xs d a).subst σ = term (xs.map (Term.subst σ)) d a := by
  induction a <;> simp only [term,plugSubst,tagTerm,joinCode,Term.subst_binary,Term.subst_zero,
    numberSubst, *]

theorem formulaSubst (σ : Fin n → Term m) (xs : List (Term n)) (d : Nat) (A : F) :
    (formula xs d A).subst σ = formula (xs.map (Term.subst σ)) d A := by
  induction A generalizing d <;> simp only [formula,termSubst,tagTerm,joinCode,Term.subst_binary,
    numberSubst, *]



theorem stripSubst (σ : Fin n → Term m) (k : Nat) (x : Term n) :
    (strip k x).subst σ = strip k (x.subst σ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [strip,ih,tl,Term.subst_unary]

theorem rowSubst (σ : Fin n → Term m) (k : Nat) (x : Term n) :
    (rowAt k x).subst σ = rowAt k (x.subst σ) := by
  induction k generalizing x with
  | zero => simp only [rowAt,lhs,tl,Term.subst_unary]
  | succ k ih => simp only [rowAt,ih,rhs,tl,Term.subst_unary]

theorem savedSubst (σ : Fin n → Term m) (k l : Nat) (x : Term n) :
    (saved k l x).map (Term.subst σ) = saved k l (x.subst σ) := by
  simp only [saved,List.map_map,Function.comp_def,valueAt,lhs,tl,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,rowSubst,root,stripSubst,TreeScan.argument,instr,fields,hd]


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
