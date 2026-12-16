import TimeTravelZF.BranchRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def firstParam (p : Term n) := Term.unary .leftCode p
def operands (p : Term n) :=
  Term.binary .pairCode (firstParam p) (.unary .leftCode (.unary .rightCode p))

def paramEq (k p d l a : Term n) : Proof Δ (.eq (.binary Source.param (atFrame k p d l) a) p) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  have e : Proof Δ (.eq (.app Source.codeP xs) (.binary .nodeCode k p)) :=
    (unaryComp .leftCode (.proj 0) xs (.equation (.proj 0 xs))).eqTrans (pairFields.left _ _)
  exact (moreEq e).eqTrans (tailEq _ _)

def gammaEq (k p d l a : Term n) : Proof Δ (.eq (.binary Source.gammaP (atFrame k p d l) a) l) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d l)) := .equation (.proj 0 xs)
  have pair := (unaryComp .rightCode _ xs e).eqTrans (pairFields.right _ _)
  exact (unaryComp .rightCode _ xs pair).eqTrans (pairFields.right _ _)

def stackFirst (f a : Term n) : Proof Δ (.eq (.binary Source.firstP f a) (hd a)) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases a Fin.elim0)
  exact firstEq (u := .proj 1) (xs := xs) (.equation (.proj 1 xs))

def stackPair (f a : Term n) :
    Proof Δ (.eq (.binary (pairCode.apply₂ Source.firstP (Lowering.tagP Source.tailP)) f a)
      (.binary .pairCode (hd a) (hd (tl a)))) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases a Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 1) xs) a) := .equation (.proj 1 xs)
  exact binaryComp .pairCode _ _ xs (firstEq e) (firstEq (moreEq e))

def stackSingle (f a : Term n) :
    Proof Δ (.eq (.binary Source.single f a) (.binary .pairCode (hd a) .zero)) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases a Fin.elim0)
  exact binaryComp .pairCode Source.firstP (.zero 2) xs (stackFirst _ _) (.equation (.zero xs))

def headParam (k p d l a : Term n) :
    Proof Δ (.eq (.binary Source.headP (atFrame k p d l) a) (firstParam p)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  exact unaryComp .leftCode Source.param xs (paramEq _ _ _ _ _)

def argsEq (k p d l a : Term n) :
    Proof Δ (.eq (.binary Source.argsP (atFrame k p d l) a) (operands p)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  exact binaryComp .pairCode Source.headP _ xs (headParam _ _ _ _ _)
    (unaryComp .leftCode _ xs (unaryComp .rightCode Source.param xs (paramEq _ _ _ _ _)))

def outputEq {g v : Program 2} {f a y : Term n} (h : Proof Δ (.eq (.binary g f a) y)) :
    Proof Δ (.eq (outputs (nodeCode.apply₂ g v) f a) y) := by
  let xs : Fin 2 → Term n := Fin.cases f (Fin.cases a Fin.elim0)
  have e := binaryComp .nodeCode g v xs h (.refl _)
  exact (mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)

def leafValue (g : Program 2) (k p d l a : Term n) :
    Proof Δ (.eq (outputs (Source.leafP g) (atFrame k p d l) a) (.binary g p l)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  exact outputEq (v := Source.stackP) (binaryComp g Source.param Source.gammaP xs
    (paramEq _ _ _ _ _) (gammaEq _ _ _ _ _))

def freshValue (c : Program 1) (g : Program 2) (k p d l a : Term n) :
    Proof Δ (.eq (outputs (Source.freshP c g) (atFrame k p d l) a)
      (.binary g (.unary c l) (hd a))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  exact outputEq (v := Source.tailP) (binaryComp g _ Source.firstP xs
    (unaryComp c Source.gammaP xs (gammaEq _ _ _ _ _)) (stackFirst _ _))

def logicalValue (g : Program 3) (u v tail : Program 2) (k p d l a : Term n)
    {x y : Term n} (param : Proof Δ (.eq (.binary u (atFrame k p d l) a) x))
    (child : Proof Δ (.eq (.binary v (atFrame k p d l) a) y)) :
    Proof Δ (.eq (outputs (nodeCode.apply₂ (g.apply₃ u Source.gammaP v) tail) (atFrame k p d l) a)
      (.ternary g x l y)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d l) (Fin.cases a Fin.elim0)
  exact outputEq (v := tail) (ternaryComp g u Source.gammaP v xs param (gammaEq _ _ _ _ _) child)

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
