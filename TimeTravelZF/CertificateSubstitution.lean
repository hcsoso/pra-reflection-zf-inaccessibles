import TimeTravelZF.CertificateSubTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Substitution
open Program Stopping Coding Indexed PRLogic Scan.MP
open Shift (raw first second)

def load (x : Program 2) := expr.apply₃ (lift x) (lift W) (.proj 2)
def atom := nodeCode.apply₂ (constNat 3 1) (nodeCode.apply₂ (load first) (load second))
def tagP := lift (lhs X)
def formulaStep := ifZero.apply₃ tagP (lift X)
  (ifLt tagP (constNat 3 2) atom
    (ifLt tagP (constNat 3 4) (lift Shift.binary) (lift Shift.quant)))
def F (x d t : Nat) := run formulaStep x d t
def ρ (x d t : Nat) := three (key x d) (memory formulaStep x d t) t

theorem lifted (f : Program 2) (x d t : Nat) :
    (lift f).eval (ρ x d t) = f.eval (row formulaStep x d t) := rfl

theorem splitValue (i p d t : Nat) :
    F (node i p) d t = if i = 0 then node i p else if i < 2 then
      atom.eval (ρ (node i p) d t) else if i < 4 then
      Shift.binary.eval (row formulaStep (node i p) d t)
      else Shift.quant.eval (row formulaStep (node i p) d t) := by
  rw [F,inspect]
  change (ifZero.apply₃ tagP (lift X) (ifLt _ _ _ (ifLt _ _ _ _))).eval (ρ _ _ _) = _
  rw [app₃,eval_ifZero,eval_ifLt,eval_ifLt,tagP,lifted,lifted,lifted,lifted,
    lhsValue,getX,fstNode,eval_constNat,eval_constNat]

theorem equalValue (x y d t : Nat) :
    F (node 1 (node x y)) d t = node 1 (node (T x d t) (T y d t)) := by
  rw [splitValue]
  change atom.eval (ρ (node 1 (node x y)) d t) = _
  simp only [atom,load,app₂,eval_nodeCode,eval_constNat,app₃,lifted,first,second,raw,lhsValue,
    rhsValue,getX,getD,fstNode,sndNode,project]
  rfl

theorem binaryValue (i x y d t : Nat) :
    Shift.binary.eval (row formulaStep (node i (node x y)) d t) =
      node i (node (F x d t) (F y d t)) := by
  let r := row formulaStep (node i (node x y)) d t
  have l : first.eval r = x := by rw [first,lhsValue,raw,rhsValue,getX,sndNode,fstNode]
  have u : second.eval r = y := by rw [second,rhsValue,raw,rhsValue,getX,sndNode,sndNode]
  have a : (fetch first W).eval r = F x d t :=
    child l getD (fixed _ (Nat.lt_trans (left_lt_node _ _) (right_lt_node _ _)))
  have b : (fetch second W).eval r = F y d t :=
    child u getD (fixed _ (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)))
  rw [Shift.binary,app₂,app₂,eval_nodeCode,eval_nodeCode,lhsValue,getX,fstNode,a,b]

theorem quantValue (i x d t : Nat) :
    Shift.quant.eval (row formulaStep (node i x) d t) = node i (F x (d+1) t) := by
  have u : raw.eval (row formulaStep (node i x) d t) = x := by rw [raw,rhsValue,getX,sndNode]
  rw [Shift.quant,app₂,eval_nodeCode,lhsValue,getX,fstNode]
  exact congrArg (node i) (child u ((Symbol.succEval _ _).trans
    (congrArg Nat.succ getD)) (Indexed.deeper _ (right_lt_node _ _)))

theorem mapFormula {n m d t : Nat} {σ : Fin n → Term m} (A : Formula n) (ok : Fits σ d t) :
    F (formula A) d t = formula (A.subst σ) := by
  induction A generalizing m d with
  | falsum => rw [formula,splitValue]; rfl
  | eq x y => rw [formula,equalValue,mapTerm ok,mapTerm ok]; rfl
  | imp A B u v | conj A B u v =>
    rw [formula,splitValue,binaryValue,u ok,v ok]; rfl
  | all A ih | ex A ih =>
    rw [formula,splitValue,quantValue,ih (deeper ok)]; rfl

def instantiate := (scanWith formulaStep).apply₃ (.proj 0) (.zero 2) (.proj 1)
def successor := instantiate.apply₂ (Shift.form.apply₂ (.proj 0) (constNat 1 1))
  (constNat 1 (term (Term.unary .succ (.var 0) : Term 1)))

theorem instantiateEq {n : Nat} (A : Formula (n+1)) (x : Term n) :
    instantiate.eval (two (formula A) (term x)) = formula (A.instantiate x) :=
  mapFormula A (ground x)

theorem successorEq {n : Nat} (A : Formula (n+1)) :
    successor.eval (Fin.cases (formula A) Fin.elim0) = formula (PRA.atSuccessor A) := by
  have ins : Shift.form.eval (two (formula A) 1) =
      formula (A.rename (Shift.insert (n+1) 1)) := Shift.mapFormula _ _
  rw [successor,app₂,app₂,project,Fin.cases_zero,eval_constNat,eval_constNat,ins]
  let t : Term (n+1) := .unary .succ (.var 0)
  have e : term (Term.unary .succ (.var 0) : Term 1) = term t := rfl
  rw [e,instantiateEq,Formula.instantiate,Formula.subst_rename,TI.skipHistory]
  have sub : (Fin.cases t Term.var) ∘ (Fin.cases 0 (fun i : Fin n => i.succ.succ)) =
      (Fin.cases t (fun i : Fin n => Term.var i.succ) : Fin (n+1) → Term (n+1)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [sub]
  rfl

end TimeTravelZF.Arithmetic.Certificate.Substitution