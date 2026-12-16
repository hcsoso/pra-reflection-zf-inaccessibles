import TimeTravelZF.TreeUnary

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan Lowering

def twice (a : Term n) := tagTerm 8 (tagTerm 8 a)
def doubleP : Program 2 := fixed 8 (fixed 8 (.proj 0))
def pushP : Program 2 := nodeCode.apply₂ (.proj 0) (.proj 1)
def doubleRule := unaryRule 5 doubleP pushP

def doubleEq (a g : Term n) : Proof Δ (.eq (.binary doubleP a g) (twice a)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases g Fin.elim0)
  exact fixedEq 8 (fixedEq 8 (p := .proj 0) (xs := xs) (.equation (.proj 0 xs)))

def pushEq (a g : Term n) : Proof Δ (.eq (.binary pushP a g) (push a g)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases g Fin.elim0)
  exact binaryComp .nodeCode (.proj 0) (.proj 1) xs (.equation (.proj 0 xs)) (.equation (.proj 1 xs))

def doubleIntro {q : Program 3} (path : Includes doubleRule q) {a g l : Term n}
    (mem : Proof Δ (present g (twice a))) (ok : Proof Δ (provesAt q l (push a g))) :
    Proof Δ (provesAt q (unaryCell 5 a g l) g) :=
  unaryIntro path (doubleEq a g) (pushEq a g) mem ok

def doubleElim {q : Program 3} {x g : Term n} (h : Proof Δ (enabled doubleRule q x g)) :
    Proof Δ (.conj (.eq x (unaryCell 5 (argument x) g (lhs x)))
      (.conj (present g (twice (argument x))) (provesAt q (lhs x) (push (argument x) g)))) :=
  unaryElim h (doubleEq _ _) (pushEq _ _)

def lowerDouble (a g l : Term n) :=
  cutCell a g l (clashCell (tagTerm 8 a) (deniedCtx a g))

def lowerDoubleIntro {q : Program 3} (cuts : Includes cutRule q) (clashes : Includes clashRule q)
    {a g l : Term n} (mem : Proof Δ (present g (twice a)))
    (ok : Proof Δ (provesAt q l (push a g))) :
    Proof Δ (provesAt q (lowerDouble a g l) g) :=
  cut cuts ok (clash clashes (presentHead _ _) (presentTail _ mem))

def lowerDoubleEq {k : Nat} {op gamma left : Program k} {xs : Fin k → Term n} {a g l : Term n}
    (e : Proof Δ (.eq (.app op xs) (tagTerm 5 a)))
    (v : Proof Δ (.eq (.app gamma xs) g)) (b : Proof Δ (.eq (.app left xs) l)) :
    Proof Δ (.eq (.app (unaryP op gamma left) xs) (lowerDouble a g l)) := by
  have tag := (firstEq e).eqTrans (headEq (.numeral 5) a)
  have body := (moreEq e).eqTrans (tailEq (.numeral 5) a)
  have lo := (binaryComp .sub _ _ xs (numeralEquation xs 5) tag).eqTrans (diffSelf _)
  have hi := (binaryComp .sub _ _ xs (numeralEquation xs 6) tag).eqTrans
    ((mapTwo .sub (numeralSum 5 1).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  have neg := fixedEq 8 body
  have z := numeralEquation (Δ := Δ) xs 0
  have leaf := buildCell 0 (fixedEq 0 neg) (binaryComp .nodeCode _ _ xs neg v) z z
  exact takeZero _ _ _ xs lo (takeSucc _ _ _ xs (i := .zero) hi
    (buildCell 3 (fixedEq 2 body) v b leaf))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
