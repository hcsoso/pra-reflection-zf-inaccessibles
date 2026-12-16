import TimeTravelZF.BookNumber

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Eval
open Source.Quote Library.Encode
variable {w a b c d : Term n}
open Rename
def addEq (a b w : Term n) :
    Proof Δ (.eq (atCode (joinCode 3 a b) w) (.binary .add (atCode a w) (atCode b w))) := by
  let ys := inputs (joinCode 3 a b) w
  have k := index (Δ := Δ) 3 (.binary .pairCode a b) w
  have p := data (Δ := Δ) 3 (.binary .pairCode a b) w
  have l := get ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have r := get ((unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  exact (courseEquation step _ w).eqTrans (skipLt 1 2 _ k (skipLt 2 1 _ k
    (skipLt 3 0 _ k (takeLt 3 _ k (binaryComp .add _ _ ys l r)))))

def mulEq (a b w : Term n) :
    Proof Δ (.eq (atCode (joinCode 4 a b) w) (.binary .mul (atCode a w) (atCode b w))) := by
  let ys := inputs (joinCode 4 a b) w
  have k := index (Δ := Δ) 4 (.binary .pairCode a b) w
  have p := data (Δ := Δ) 4 (.binary .pairCode a b) w
  have l := get ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have r := get ((unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  exact (courseEquation step _ w).eqTrans (skipLt 1 3 _ k (skipLt 2 2 _ k
    (skipLt 3 1 _ k (skipLt 4 0 _ k (binaryComp .mul _ _ ys l r)))))

def slots (w : Term n) (i : Nat) := Env.get w (.numeral i)

def valueEq (t : Num) (w : Term n) :
    Proof Δ (.eq (atCode (val (num t)) w) (interpret (slots w) t)) := by
  match t with
  | .var i =>
    exact (mapTwo numberValue (Encode.tag 0 (numeralEquation Encode.args i)) (.refl w)).eqTrans
      (variableEq _ _)
  | .zero =>
    exact (mapTwo numberValue (Encode.tag 1 Encode.zero) (.refl w)).eqTrans (zeroEq _ _)
  | .succ a =>
    exact (mapTwo numberValue (Encode.tag 2 (ident (num a))) (.refl w)).eqTrans
      ((succEq _ _).eqTrans (mapOne .succ (valueEq a w)))
  | .add a b =>
    exact (mapTwo numberValue (Encode.tag 3 (Encode.join (ident (num a)) (ident (num b)))) (.refl w)).eqTrans
      ((addEq _ _ _).eqTrans (mapTwo .add (valueEq a w) (valueEq b w)))
  | .mul a b =>
    exact (mapTwo numberValue (Encode.tag 4 (Encode.join (ident (num a)) (ident (num b)))) (.refl w)).eqTrans
      ((mulEq _ _ _).eqTrans (mapTwo .mul (valueEq a w) (valueEq b w)))
termination_by structural t

def frameEq (w : Term n) (t : Num) :
    Proof Δ (.eq (.binary numberAt w (val (num t))) (interpret (slots (Env.nums w)) t)) :=
  (Env.numberEq _ _).eqTrans (valueEq t _)

def frameCalculation {Γ : Ctx} {t u : Num} {e : Aux.Equation}
    (ok : Equations Δ Γ (slots (Env.nums w))) (checked : e.check Γ t u = true) :
    Proof Δ (.eq (.binary numberAt w (val (num t))) (.binary numberAt w (val (num u)))) :=
  (frameEq _ _).eqTrans ((equation ok checked).eqTrans (frameEq _ _).symmEq)
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
