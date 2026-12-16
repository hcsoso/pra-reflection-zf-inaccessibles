import TimeTravelZF.BookFill

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
def protectSlot : Program 2 :=
  let i : Program 2 := .proj 0
  let depth := leftCode.apply₁ (.proj 1)
  let ns := rightCode.apply₁ (.proj 1)
  ifLt i depth (fixed 1 i) (fixed 0 (getDefault.apply₂ ns (sub.apply₂ i depth)))
def zeroSlot : Program 2 := fixed 0 (.zero 2)
def closeCode := paramCourse (step protectSlot zeroSlot)

def atDepth (d : Nat) (ns : Term n) (i : Nat) : E n :=
  if i < d then .bound i else .lit (Eval.slots ns (i-d))
def read (ν : Nat → E n) : Num → E n
  | .var i => ν i
  | .zero => .lit .zero
  | .succ t => inc (read ν t)
  | .add t u => combine false (read ν t) (read ν u)
  | .mul t u => combine true (read ν t) (read ν u)

def slotEq (i d : Nat) (ns : Term n) :
    Proof Δ (.eq (.binary protectSlot (.numeral i) (request d ns)) (encode (atDepth d ns i))) := by
  let ys : Fin 2 → Term n := Fin.cases (.numeral i) (Fin.cases (request d ns) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (.numeral i)) := .equation (.proj 0 ys)
  have f : Proof Δ (.eq (.app (.proj 1) ys) (request d ns)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys f).eqTrans (pairFields.right _ _)
  have diff := binaryComp .sub _ _ ys l e
  unfold atDepth
  split
  · rename_i lt
    have live := diffLive (Raise.numeralLe (Δ := Δ) (i+1) d lt)
    exact takeSucc _ _ _ ys (diff.eqTrans (.impElim (zeroCases _) live)) (fixedEq 1 e)
  · rename_i ge
    have le := Nat.le_of_not_gt ge
    have sum := numeralSum (Δ := Δ) d (i-d)
    rw [Nat.add_sub_of_le le] at sum
    have out := (binaryComp .sub _ _ ys e l).eqTrans
      ((mapTwo .sub sum.symmEq (.refl _)).eqTrans (cancelFirst _ _))
    exact takeZero _ _ _ ys (diff.eqTrans (Commute.boundZero (Raise.numeralLe d i le)))
      (fixedEq 0 (binaryComp getDefault _ _ ys r out))

def closeEq (d : Nat) (ns : Term n) (t : Num) :
    Proof Δ (.eq (.binary closeCode (val (num t)) (request d ns)) (encode (read (atDepth d ns) t))) := by
  match t with
  | .var i =>
    exact (mapTwo closeCode (Encode.tag 0 (numeralEquation Encode.args i)) (.refl _)).eqTrans
      ((lowEq protectSlot zeroSlot _ _).eqTrans (slotEq i d ns))
  | .zero =>
    let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases (request d ns) Fin.elim0)
    exact (mapTwo closeCode (Encode.tag 1 Encode.zero) (.refl _)).eqTrans
      ((highEq protectSlot zeroSlot _ _).eqTrans (fixedEq 0 (.equation (.zero ys))))
  | .succ a =>
    exact (mapTwo closeCode (Encode.tag 2 (ident (num a))) (.refl _)).eqTrans
      (succEq protectSlot zeroSlot (closeEq d ns a))
  | .add a b =>
    exact (mapTwo closeCode (Encode.tag 3 (Encode.join (ident (num a)) (ident (num b)))) (.refl _)).eqTrans
      (binEq protectSlot zeroSlot false (closeEq d ns a) (closeEq d ns b))
  | .mul a b =>
    exact (mapTwo closeCode (Encode.tag 4 (Encode.join (ident (num a)) (ident (num b)))) (.refl _)).eqTrans
      (binEq protectSlot zeroSlot true (closeEq d ns a) (closeEq d ns b))
termination_by structural t
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
