import TimeTravelZF.AnchorStructural

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Exit
open Script.Scan Anchor Lowering
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg : Term n}

def ctl (shape : Term n) (op : Nat) (body ctx l r pc w xs : Term n) :=
  pair (push (Stock.cellTerm shape (push (.numeral op) body) ctx l r) pc) (pair w xs)

def env (c : Term n) : Fin 1 → Term n := Fin.cases c Fin.elim0
def instr := tagP leftCode
def metaP := rightCode.apply₁ (tagP instr)
def opP := leftCode.apply₁ metaP
def ctxP := rightCode.apply₁ metaP
def childP := leftCode.apply₁ (bodyP instr)
def frameP := leftCode.apply₁ rightCode
def slotsP := rightCode.apply₁ rightCode
def operand := bodyP opP

structure Fields (Δ : List (Formula n)) (c : Term n) (op : Nat)
    (body ctx l w xs : Term n) where
  tag : Proof Δ (.eq (.unary opcode c) (.numeral op))
  data : Proof Δ (.eq (.unary operand c) body)
  ctxEq : Proof Δ (.eq (.unary ctxP c) ctx)
  child : Proof Δ (.eq (.unary childP c) l)
  frameEq : Proof Δ (.eq (.unary frameP c) w)
  slots : Proof Δ (.eq (.unary slotsP c) xs)

def project (shape : Term n) (op : Nat) (body ctx l r pc w xs : Term n) :
    Fields Δ (ctl shape op body ctx l r pc w xs) op body ctx l w xs := by
  let c := ctl shape op body ctx l r pc w xs
  let ys := env c
  have first : Proof Δ (.eq (.app .leftCode ys)
      (push (Stock.cellTerm shape (push (.numeral op) body) ctx l r) pc)) := pairFields.left _ _
  have saved : Proof Δ (.eq (.app .rightCode ys) (pair w xs)) := pairFields.right _ _
  have cell := (firstEq first).eqTrans (headEq _ _)
  have key := (firstEq cell).eqTrans (headEq _ _)
  have children := (moreEq cell).eqTrans (tailEq _ _)
  have info := (unaryComp .rightCode _ ys key).eqTrans (pairFields.right _ _)
  have cmd := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  exact ⟨(firstEq cmd).eqTrans (headEq _ _), (moreEq cmd).eqTrans (tailEq _ _),
    (unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _),
    (unaryComp .leftCode _ ys children).eqTrans (pairFields.left _ _),
    (unaryComp .leftCode _ ys saved).eqTrans (pairFields.left _ _),
    (unaryComp .rightCode _ ys saved).eqTrans (pairFields.right _ _)⟩

def get (g xs a : Term n) := Term.ternary readSlot g xs a
def neg (a : Term n) := push (.numeral 8) a
def query (a : Program 1) := readSlot.apply₃ ctxP slotsP a

variable {op : Nat} {q : Program 1}

def Fields.read (f : Fields Δ c op d g l w xs) (e : Proof Δ (.eq (.app q (env c)) a)) :
    Proof Δ (.eq (.app (query q) (env c)) (get g xs a)) :=
  ternaryComp readSlot _ _ _ (env c) f.ctxEq f.slots e

def tagged (i : Nat) (e : Proof Δ (.eq (.app q (env c)) a)) :
    Proof Δ (.eq (.app (fixed i q) (env c)) (push (.numeral i) a)) :=
  binaryComp .nodeCode _ _ (env c) (numeralEquation _ i) e

def Fields.deny (f : Fields Δ c op d g l w xs) (e : Proof Δ (.eq (.app q (env c)) a)) :
    Proof Δ (.eq (.app (query (fixed 8 q)) (env c)) (get g xs (neg a))) :=
  f.read (tagged 8 e)

end TreeScan.Travel.Exit

end TimeTravelZF.Aux.Replay.Numeric.Internal
