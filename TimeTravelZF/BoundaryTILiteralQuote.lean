import TimeTravelZF.BoundaryTILiteralFormula
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}

open Source.Quote Library.Encode
open Rows (count)

def quote (k : Nat) : Builds Δ (num (count k)) (numeral (.numeral k)) := by
  match k with
  | 0 => exact (Encode.tag 1 Encode.zero).eqTrans zero.symmEq
  | k+1 => exact (Encode.tag 2 (quote k)).eqTrans (succ _).symmEq
termination_by structural k

abbrev sub (k d : Nat) := Partial.descend (ZF.push (count k) Signed.Term.var) d

theorem closed (k : Nat) : subTerm nextVar (count k) = count k := by
  induction k <;> simp only [count,subTerm, *]

theorem atSlot (k d j : Nat) : sub k d j =
    if j < d then .var j else if j = d then count k else .var (j-1) := by
  induction d generalizing j with
  | zero => cases j <;> simp [sub,Partial.descend,ZF.push]
  | succ d ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change subTerm nextVar (sub k d j) = _
      rw [ih]
      by_cases a : j < d
      · simp [a,subTerm,nextVar]
      by_cases b : j = d
      · subst j; simp [closed]
      have e : j-1+1 = j := by omega
      simp [a,b,subTerm,nextVar,e]

def plugQuote (k d j : Nat) : Builds Δ (num (sub k d j)) (plug d (.numeral k) j) := by
  rw [atSlot,plug]
  split
  · exact ident _
  split
  · exact quote k
  · exact ident _

def termQuote (k d : Nat) (a : Num) :
    Builds Δ (num (subTerm (sub k d) a)) (term d (.numeral k) a) := by
  match a with
  | .var j => exact plugQuote k d j
  | .zero => exact Encode.tag 1 Encode.zero
  | .succ a => exact Encode.tag 2 (termQuote k d a)
  | .add a b => exact Encode.tag 3 (Encode.join (termQuote k d a) (termQuote k d b))
  | .mul a b => exact Encode.tag 4 (Encode.join (termQuote k d a) (termQuote k d b))
termination_by structural a

def formulaQuote (k d : Nat) (A : F) :
    Builds Δ (form (A.substN (sub k d))) (formula (.numeral k) d A) := by
  match A with
  | .eq a b => exact Encode.tag 0 (Encode.join (numeralEquation args a) (numeralEquation args b))
  | .mem a b => exact Encode.tag 1 (Encode.join (numeralEquation args a) (numeralEquation args b))
  | .prec a b => exact Encode.tag 2 (Encode.join (numeralEquation args a) (numeralEquation args b))
  | .roof a => exact Encode.tag 3 (numeralEquation args a)
  | .bank a => exact Encode.tag 4 (numeralEquation args a)
  | .row t a => exact Encode.tag 5 (Encode.join (termQuote k d t) (numeralEquation args a))
  | .numEq t s => exact Encode.tag 6 (Encode.join (termQuote k d t) (termQuote k d s))
  | .lt t s => exact Encode.tag 7 (Encode.join (termQuote k d t) (termQuote k d s))
  | .neg A => exact Encode.tag 8 (formulaQuote k d A)
  | .conj A B => exact Encode.tag 9 (Encode.join (formulaQuote k d A) (formulaQuote k d B))
  | .ex A => exact Encode.tag 10 (formulaQuote k d A)
  | .exN A => exact Encode.tag 11 (formulaQuote k (d+1) A)
termination_by structural A

def instanceQuote (k : Nat) (A : F) :
    Builds Δ (form (A.instN (count k))) (formula (.numeral k) 0 A) :=
  formulaQuote k 0 A

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
