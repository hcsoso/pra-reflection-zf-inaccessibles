import TimeTravelZF.TreeCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def contextOf : Program 1 := rightCode.apply₁ (rightCode.apply₁ tailP)

def contextEq (x : Term n) :
    Proof Δ (.eq (.unary contextOf x) (ctx x)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact unaryComp .rightCode _ xs (unaryComp .rightCode _ xs
    (unaryComp .leftCode .pred xs (.refl _)))

def cellContext (s u g l r : Term n) :
    Proof Δ (.eq (ctx (Stock.cellTerm s u g l r)) g) := by
  have header := headEq (Δ := Δ) (.binary .pairCode s (.binary .pairCode u g))
    (.binary .pairCode l r)
  have key := (mapOne .rightCode header).eqTrans (pairFields.right _ _)
  exact (mapOne .rightCode key).eqTrans (pairFields.right _ _)

def ctxMap {x y : Term n} (eq : Proof Δ (.eq x y)) :
    Proof Δ (.eq (ctx x) (ctx y)) :=
  (contextEq x).symmEq.eqTrans ((mapOne contextOf eq).eqTrans (contextEq y))

/-- At a child edge the caller supplies an expected context. -/
def checkAt (rule : Program 3) : Program 2 :=
  gate (contextOf.apply₁ (.proj 0)) (.proj 1) ((scan rule).apply₁ (.proj 0))

def provesAt (rule : Program 3) (x g : Term n) := Formula.eq (.binary (checkAt rule) x g) .one

def enter {rule : Program 3} {x g : Term n}
    (ok : Proof Δ (accepted rule x)) (same : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (provesAt rule x g) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases g Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  exact gateIntro (a := contextOf.apply₁ (.proj 0)) (b := .proj 1)
    (c := (scan rule).apply₁ (.proj 0)) (xs := xs)
    ((unaryComp contextOf _ xs a).eqTrans (contextEq x)) (.equation (.proj 1 xs))
    same ((unaryComp (scan rule) _ xs a).eqTrans ok)

def recover {rule : Program 3} {x g : Term n} (h : Proof Δ (provesAt rule x g)) :
    Proof Δ (.conj (.eq (ctx x) g) (accepted rule x)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases g Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have k := gateElim (a := contextOf.apply₁ (.proj 0)) (b := .proj 1)
    (c := (scan rule).apply₁ (.proj 0)) (xs := xs)
    ((unaryComp contextOf _ xs a).eqTrans (contextEq x)) (.equation (.proj 1 xs)) h
  exact .conjIntro (.conjLeft k)
    ((unaryComp (scan rule) _ xs a).symmEq.eqTrans (.conjRight k))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
