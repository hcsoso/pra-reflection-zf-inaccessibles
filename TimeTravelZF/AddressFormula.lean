import TimeTravelZF.SourceOperands

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan
open ZF.Bisimulation

def addressFormula (j : Nat) (p l x y : Term n) : Term n :=
  match j with
  | 0 => .binary (Source.clash templates) p l
  | 1 => .binary (Source.reflexivity) p l
  | 2 => .binary (Source.substitution) p l
  | 3 => .binary (Source.axiomsP Source.Family.separationProof Source.replacementProof) p l
  | 4 => .binary Source.freshCell (.unary (Source.ctx templates) l) x
  | 5 => .ternary (Source.binary templates 1 3) (operands p) l (.binary .pairCode x .zero)
  | 6 => .ternary (Source.binary templates 2 4) (operands p) l (.binary .pairCode x y)
  | 7 => .ternary (Source.unary templates 6) (firstParam p) l x
  | 8 => .ternary (Source.instanceP templates) (operands p) l x
  | 9 => .ternary (Source.unary templates 5) (firstParam p) l x
  | 10 => .ternary (Source.cut templates) (firstParam p) l (.binary .pairCode x y)
  | _ => .zero

def addressEq (j : Nat) (lt : j < 11) (k p d l a : Term n) :
    Proof Δ (.eq (outputs (executableBranches j) (atFrame k p d l) a)
      (addressFormula j p l (hd a) (hd (tl a)))) := by
  match j with
  | 0 => exact leafValue (Source.clash templates) k p d l a
  | 1 => exact leafValue (Source.reflexivity) k p d l a
  | 2 => exact leafValue (Source.substitution) k p d l a
  | 3 => exact leafValue (Source.axiomsP Source.Family.separationProof Source.replacementProof) k p d l a
  | 4 => exact freshValue (Source.ctx templates) Source.freshCell k p d l a
  | 5 =>
    exact logicalValue (Source.binary templates 1 3) Source.argsP Source.single Source.tailP
      k p d l a (argsEq _ _ _ _ _) (stackSingle _ _)
  | 6 =>
    exact logicalValue (Source.binary templates 2 4) Source.argsP (pairCode.apply₂ Source.firstP (Lowering.tagP Source.tailP)) (Lowering.bodyP Source.tailP)
      k p d l a (argsEq _ _ _ _ _) (stackPair _ _)
  | 7 =>
    exact logicalValue (Source.unary templates 6) Source.headP Source.firstP Source.tailP
      k p d l a (headParam _ _ _ _ _) (stackFirst _ _)
  | 8 =>
    exact logicalValue (Source.instanceP templates) Source.argsP Source.firstP Source.tailP
      k p d l a (argsEq _ _ _ _ _) (stackFirst _ _)
  | 9 =>
    exact logicalValue (Source.unary templates 5) Source.headP Source.firstP Source.tailP
      k p d l a (headParam _ _ _ _ _) (stackFirst _ _)
  | 10 =>
    exact logicalValue (Source.cut templates) Source.headP (pairCode.apply₂ Source.firstP (Lowering.tagP Source.tailP)) (Lowering.bodyP Source.tailP)
      k p d l a (headParam _ _ _ _ _) (stackPair _ _)
  | j+11 => exact False.elim (by omega)

def samePremises (j : Nat) (lt : j < 11) (p l a b : Term n)
    (first : 0 < premiseCount j → Proof Δ (.eq (hd a) (hd b)))
    (second : 1 < premiseCount j → Proof Δ (.eq (hd (tl a)) (hd (tl b)))) :
    Proof Δ (.eq (addressFormula j p l (hd a) (hd (tl a)))
      (addressFormula j p l (hd b) (hd (tl b)))) := by
  match j with
  | 0 => exact .refl (.binary (Source.clash templates) p l)
  | 1 => exact .refl (.binary (Source.reflexivity) p l)
  | 2 => exact .refl (.binary (Source.substitution) p l)
  | 3 => exact .refl (.binary (Source.axiomsP Source.Family.separationProof Source.replacementProof) p l)
  | 4 => exact mapTwo Source.freshCell (.refl (.unary (Source.ctx templates) l)) (first (by decide))
  | 5 => exact mapThree (Source.binary templates 1 3) (.refl (operands p)) (.refl l) (mapTwo .pairCode (first (by decide)) (.refl .zero))
  | 6 => exact mapThree (Source.binary templates 2 4) (.refl (operands p)) (.refl l) (mapTwo .pairCode (first (by decide)) (second (by decide)))
  | 7 => exact mapThree (Source.unary templates 6) (.refl (firstParam p)) (.refl l) (first (by decide))
  | 8 => exact mapThree (Source.instanceP templates) (.refl (operands p)) (.refl l) (first (by decide))
  | 9 => exact mapThree (Source.unary templates 5) (.refl (firstParam p)) (.refl l) (first (by decide))
  | 10 => exact mapThree (Source.cut templates) (.refl (firstParam p)) (.refl l) (mapTwo .pairCode (first (by decide)) (second (by decide)))
  | j+11 => exact False.elim (by omega)

def independent (j : Nat) (lt : j < 11) (k p d l a b : Term n)
    (first : 0 < premiseCount j → Proof Δ (.eq (hd a) (hd b)))
    (second : 1 < premiseCount j → Proof Δ (.eq (hd (tl a)) (hd (tl b)))) :
    Proof Δ (.eq (outputs (executableBranches j) (atFrame k p d l) a)
      (outputs (executableBranches j) (atFrame k p d l) b)) :=
  (addressEq j lt _ _ _ _ _).eqTrans ((samePremises j lt p l a b first second).eqTrans
    (addressEq j lt _ _ _ _ _).symmEq)

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
