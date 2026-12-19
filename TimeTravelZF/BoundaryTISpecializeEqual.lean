import TimeTravelZF.BoundaryTISpecializeRead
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

variable {xs ys : List (Term n)}
def Same.argEq (h : Same Δ xs ys) (d j : Nat) :
    Proof Δ (.eq (argument xs d j) (argument ys d j)) := by
  by_cases hj : j < xs.length
  · have hy : j < ys.length := h.len ▸ hj
    simp only [argument,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hy]
    exact mapOne Literal.program (h.get j hj)
  · have hx : xs.length ≤ j := by omega
    have hy : ys.length ≤ j := h.len ▸ hx
    simp only [argument,List.getElem?_eq_none hx,List.getElem?_eq_none hy,h.len]
    exact .refl _

def Same.slotEq (h : Same Δ xs ys) (d j : Nat) :
    Proof Δ (.eq (plug xs d j) (plug ys d j)) := by
  unfold plug
  split
  · exact .refl _
  · exact h.argEq d _

def joinEq {a b c d : Term n} (k : Nat) (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (joinCode k a c) (joinCode k b d)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .pairCode e f)

def tagEq {a b : Term n} (k : Nat) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (tagTerm k a) (tagTerm k b)) :=
  mapTwo .nodeCode (.refl _) e

def Same.termEq (h : Same Δ xs ys) (d : Nat) (a : Num) :
    Proof Δ (.eq (term xs d a) (term ys d a)) := by
  match a with
  | .var j => exact h.slotEq d j
  | .zero => exact .refl _
  | .succ t => exact tagEq 2 (h.termEq d t)
  | .add s t => exact joinEq 3 (h.termEq d s) (h.termEq d t)
  | .mul s t => exact joinEq 4 (h.termEq d s) (h.termEq d t)
termination_by structural a

def Same.formEq (h : Same Δ xs ys) (d : Nat) (A : F) :
    Proof Δ (.eq (formula xs d A) (formula ys d A)) := by
  match A with
  | .eq .. | .mem .. | .prec .. | .roof .. | .bank .. => exact .refl _
  | .row t _ => exact joinEq 5 (h.termEq d t) (.refl _)
  | .numEq s t => exact joinEq 6 (h.termEq d s) (h.termEq d t)
  | .lt s t => exact joinEq 7 (h.termEq d s) (h.termEq d t)
  | .neg a => exact tagEq 8 (h.formEq d a)
  | .conj a b => exact joinEq 9 (h.formEq d a) (h.formEq d b)
  | .ex a => exact tagEq 10 (h.formEq d a)
  | .exN a => exact tagEq 11 (h.formEq (d+1) a)
termination_by structural A


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
