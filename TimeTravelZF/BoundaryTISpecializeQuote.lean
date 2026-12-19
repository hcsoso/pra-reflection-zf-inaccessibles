import TimeTravelZF.BoundaryTISpecializeWidth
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

open Library.Encode
theorem emptySlot (d j : Nat) : plug (n := n) [] d j = val (num (.var j)) := by
  unfold plug
  split
  · rfl
  · simp [argument,Nat.add_sub_of_le (show d ≤ j by omega)]

def termQuote (d : Nat) (a : Num) :
    Builds Δ (num a) (term [] d a) := by
  match a with
  | .var j => rw [term,emptySlot]
              exact ident _
  | .zero => exact Encode.tag 1 Encode.zero
  | .succ a => exact Encode.tag 2 (termQuote d a)
  | .add a b => exact Encode.tag 3 (Encode.join (termQuote d a) (termQuote d b))
  | .mul a b => exact Encode.tag 4 (Encode.join (termQuote d a) (termQuote d b))
termination_by structural a

def formulaQuote (d : Nat) (A : F) :
    Builds Δ (form A) (formula [] d A) := by
  match A with
  | .eq a b => exact Encode.tag 0 (Encode.join (numeralEquation args a) (numeralEquation args b))
  | .mem a b => exact Encode.tag 1 (Encode.join (numeralEquation args a) (numeralEquation args b))
  | .prec a b => exact Encode.tag 2 (Encode.join (numeralEquation args a) (numeralEquation args b))
  | .roof a => exact Encode.tag 3 (numeralEquation args a)
  | .bank a => exact Encode.tag 4 (numeralEquation args a)
  | .row t a => exact Encode.tag 5 (Encode.join (termQuote d t) (numeralEquation args a))
  | .numEq t s => exact Encode.tag 6 (Encode.join (termQuote d t) (termQuote d s))
  | .lt t s => exact Encode.tag 7 (Encode.join (termQuote d t) (termQuote d s))
  | .neg A => exact Encode.tag 8 (formulaQuote d A)
  | .conj A B => exact Encode.tag 9 (Encode.join (formulaQuote d A) (formulaQuote d B))
  | .ex A => exact Encode.tag 10 (formulaQuote d A)
  | .exN A => exact Encode.tag 11 (formulaQuote (d+1) A)
termination_by structural A


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
