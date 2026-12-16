import TimeTravelZF.TreeGates

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

def push (a g : Term n) := Term.binary .nodeCode a g
def deniedCtx (a g : Term n) := push (tagTerm 8 a) g
def cutCell (a g l r : Term n) := Stock.cellTerm (.numeral 3) (tagTerm 2 a) g l r

/-- Structural part of cut. The two child contexts include the asserted
formula and its negation. Width bounds are a separate obligation. -/
def cutRule : Program 3 :=
  gate current (cutP argumentP contextP leftP rightP)
    (gate (contextOf.apply₁ leftP) (nodeCode.apply₂ argumentP contextP)
      (gate (contextOf.apply₁ rightP) (nodeCode.apply₂ (fixed 8 argumentP) contextP)
        (gate (.proj 1) (constNat 3 1) (.proj 2))))

def cutConditions (x a g l r y z : Term n) :=
  Formula.conj (.eq x (cutCell a g l r))
    (.conj (.eq (ctx l) (push a g))
      (.conj (.eq (ctx r) (deniedCtx a g)) (.conj (.eq y .one) (.eq z .one))))

def cutTest (x a g l r y z : Term n)
    (ea : Proof Δ (.eq (argument x) a)) (eg : Proof Δ (.eq (ctx x) g))
    (el : Proof Δ (.eq (lhs x) l)) (er : Proof Δ (.eq (rhs x) r)) :
    Tests Δ (input x y z) cutRule (cutConditions x a g l r y z) := by
  let xs := input x y z
  have i := currentEq (Δ := Δ) x y z
  have u := (argumentEq x y z).eqTrans ea
  have v := (readCtx i).eqTrans eg
  have b := (leftEq x y z).eqTrans el
  have c := (rightEq x y z).eqTrans er
  have byLeft : Proof Δ (.eq (.app (.proj 1) xs) y) := .equation (.proj 1 xs)
  have byRight : Proof Δ (.eq (.app (.proj 2) xs) z) := .equation (.proj 2 xs)
  exact guardTest i (buildCell 3 (fixedEq 2 u) v b c)
    (guardTest (readCtx b) (binaryComp .nodeCode _ _ xs u v)
      (guardTest (readCtx c) (binaryComp .nodeCode _ _ xs (fixedEq 8 u) v)
        (guardTest byLeft (oneEq xs) (finalTest byRight))))

def cutIntro {rule : Program 3} {a g l r : Term n}
    (left : Proof Δ (provesAt rule l (push a g)))
    (right : Proof Δ (provesAt rule r (deniedCtx a g))) :
    Proof Δ (.eq (.ternary cutRule (cutCell a g l r)
      (.unary (scan rule) l) (.unary (scan rule) r)) .one) := by
  have b := recover left
  have c := recover right
  exact (cutTest (cutCell a g l r) a g l r _ _ (cellArgument _ _ _ _ _ _)
    (cellContext _ _ _ _ _) (cellLeft _ _ _ _ _) (cellRight _ _ _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro (.conjLeft b) (.conjIntro (.conjLeft c)
        (.conjIntro (.conjRight b) (.conjRight c)))))

def cutElim {rule : Program 3} {x g : Term n}
    (same : Proof Δ (.eq (ctx x) g))
    (ok : Proof Δ (.eq (branchValue cutRule rule x) .one)) :
    Proof Δ (.conj (.eq x (cutCell (argument x) g (lhs x) (rhs x)))
      (.conj (provesAt rule (lhs x) (push (argument x) g))
        (provesAt rule (rhs x) (deniedCtx (argument x) g)))) := by
  have p := (cutTest x (argument x) g (lhs x) (rhs x) _ _ (.refl _) same
    (.refl _) (.refl _)).elim ok
  have q := Proof.conjRight p
  have u := Proof.conjRight q
  have v := Proof.conjRight u
  exact .conjIntro (.conjLeft p) (.conjIntro
    (enter (.conjLeft v) (.conjLeft q)) (enter (.conjRight v) (.conjLeft u)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
