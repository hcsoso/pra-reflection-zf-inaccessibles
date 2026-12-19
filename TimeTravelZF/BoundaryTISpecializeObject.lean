import TimeTravelZF.BoundaryTISpecializeMatrix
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

open TreeScan.Travel.Agreement
open Literal (ObjectRules)
variable {q : Program 3} {xs : List (Term n)} {d r : Term n} {o x : Nat}

def objectCell (A : F) (x : Nat) (xs : List (Term n)) (g r : Term n) :=
  Inst.expanded (Inst.keyTerm (formula xs 0 A) (.numeral x)) g r (formula xs 0 (A.inst x))

def objectContext (A : F) (x : Nat) (xs : List (Term n)) (g : Term n) := deniedCtx (formula xs 0 (A.inst x)) g

def objectCheck (A : F) (rules : ObjectRules q)
    (neg : Proof Δ (present g (Inst.denied (formula xs 0 A))))
    (child : Proof Δ (provesAt q r (objectContext A x xs g))) :
    Proof Δ (provesAt q (objectCell A x xs g r) g) := by
  let a := formula xs 0 A
  let b := formula xs 0 (A.inst x)
  let h := push b g
  have leaf := TreeScan.clash rules.clash (presentTail (tagTerm 8 b) (presentHead b g (Δ := Δ)))
    (presentHead (tagTerm 8 b) h)
  have ctx := (Inst.childEq (Δ := Δ) a (.numeral x) h).eqTrans
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) (inst xs A x)) (.refl h))
  exact TreeScan.cut rules.cut (Inst.intro rules.inst (Inst.principalEq a (.numeral x) h)
    ctx (presentTail b neg) (presentHead b g) leaf) child

def objectWidth (A : F) (xs : List (Term n)) (g : Term n) (hx : x < o) (fit : (A.inst x).obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o))) (child : Proof Δ (WidthScan.valid r d)) :
    Proof Δ (WidthScan.valid (objectCell A x xs g r) d) := by
  have h := width xs (A.inst x) fit bound
  have ix := extendBound bound (Raise.numeralLe (x+1) o hx)
  refine WidthScan.cut h (WidthScan.instanceAt ?_) child
  exact replaceBound (.refl d) (mapOne .succ (pairFields.right _ _).symmEq) ix

def object (A : F) (rules : ObjectRules q) (hx : x < o) (fit : (A.inst x).obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o)))
    (neg : Proof Δ (present g (Inst.denied (formula xs 0 A))))
    (child : Proof Δ (Transfer.checked q d r (objectContext A x xs g))) :
    Proof Δ (Transfer.checked q d (objectCell A x xs g r) g) :=
  .conjIntro (objectCheck A rules neg (.conjLeft child))
    (objectWidth A xs g hx fit bound (.conjRight child))


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
