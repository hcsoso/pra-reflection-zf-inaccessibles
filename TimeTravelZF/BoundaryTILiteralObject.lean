import TimeTravelZF.BoundaryTILiteralRename
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open TreeScan.Travel.Agreement
variable {q : Program 3} {i g d r : Term n} {o x : Nat}

structure ObjectRules (q : Program 3) where
  cut : Includes cutRule q
  clash : Includes clashRule q
  inst : Includes Inst.rule q

def objectCell (A : F) (x : Nat) (i g r : Term n) :=
  Inst.expanded (Inst.keyTerm (formula i 0 A) (.numeral x)) g r (formula i 0 (A.inst x))

def objectContext (A : F) (x : Nat) (i g : Term n) := deniedCtx (formula i 0 (A.inst x)) g

def objectCheck (A : F) (rules : ObjectRules q)
    (neg : Proof Δ (present g (Inst.denied (formula i 0 A))))
    (child : Proof Δ (provesAt q r (objectContext A x i g))) :
    Proof Δ (provesAt q (objectCell A x i g r) g) := by
  let a := formula i 0 A
  let b := formula i 0 (A.inst x)
  let h := push b g
  have leaf := TreeScan.clash rules.clash (presentTail (tagTerm 8 b) (presentHead b g (Δ := Δ)))
    (presentHead (tagTerm 8 b) h)
  have ctx := (Inst.childEq (Δ := Δ) a (.numeral x) h).eqTrans
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) (inst i A x)) (.refl h))
  exact TreeScan.cut rules.cut (Inst.intro rules.inst (Inst.principalEq a (.numeral x) h)
    ctx (presentTail b neg) (presentHead b g) leaf) child

def objectWidth (A : F) (i g : Term n) (hx : x < o) (fit : (A.inst x).obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o))) (child : Proof Δ (WidthScan.valid r d)) :
    Proof Δ (WidthScan.valid (objectCell A x i g r) d) := by
  have pass := width i (A.inst x) fit bound
  have h := (mapTwo ObjectWalk.DiagonalRead.widthTest (.refl d) (compile (A.inst x) i).symmEq).eqTrans pass
  have ix := extendBound bound (Raise.numeralLe (x+1) o hx)
  refine WidthScan.cut h (WidthScan.instanceAt ?_) child
  exact replaceBound (.refl d) (mapOne .succ (pairFields.right _ _).symmEq) ix

def object (A : F) (rules : ObjectRules q) (hx : x < o) (fit : (A.inst x).obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o)))
    (neg : Proof Δ (present g (Inst.denied (formula i 0 A))))
    (child : Proof Δ (Transfer.checked q d r (objectContext A x i g))) :
    Proof Δ (Transfer.checked q d (objectCell A x i g r) g) :=
  .conjIntro (objectCheck A rules neg (.conjLeft child))
    (objectWidth A i g hx fit bound (.conjRight child))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
