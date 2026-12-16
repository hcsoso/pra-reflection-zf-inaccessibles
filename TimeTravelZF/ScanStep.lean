import TimeTravelZF.StackScan

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def nonzeroTerm (x : Term n) := (Formula.eq x .zero).neg

def liveEq {x y : Term n} (e : Proof Δ (.eq x y)) (h : Proof Δ (nonzeroTerm x)) :
    Proof Δ (nonzeroTerm y) :=
  .impIntro (.impElim (PRA.under _ h) ((PRA.under _ e).eqTrans assumeEq))

def needZero {x y : Term n} (h : Proof Δ (nonzeroTerm (.ternary .ifZero x y .zero))) :
    Proof Δ (.eq x .zero) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  let Γ := nonzeroTerm x :: Δ
  have e : Proof Γ (.eq x (.unary .succ (.unary .pred x))) :=
    .impElim (zeroCases x) (.logical (.premise .zero))
  exact .absurd (.impElim (PRA.under _ h)
    ((mapThree .ifZero e (.refl y) (.refl .zero)).eqTrans (succBranch _ _ _)))

def needLive {x y : Term n} (h : Proof Δ (nonzeroTerm (.ternary .ifZero x .zero y))) :
    Proof Δ (nonzeroTerm x) :=
  .impIntro (.impElim (PRA.under _ h)
    ((mapThree .ifZero assumeEq (.refl .zero) (.refl y)).eqTrans (zeroBranch _ _)))

def passLive {x y : Term n} (h : Proof Δ (nonzeroTerm x)) :
    Proof Δ (.eq (.ternary .ifZero x .zero y) y) :=
  (mapThree .ifZero (.impElim (zeroCases _) h) (.refl .zero) (.refl y)).eqTrans (succBranch _ _ _)

def requireOne (x y : Term n) :=
  Term.ternary .ifZero (.binary .sub x .one)
    (.ternary .ifZero (.binary .sub .one x) y .zero) .zero

def needOne {x y : Term n} (h : Proof Δ (nonzeroTerm (requireOne x y))) :
    Proof Δ (.eq x .one) := by
  have z := needZero h
  have next := liveEq ((mapThree .ifZero z (.refl _) (.refl .zero)).eqTrans (zeroBranch _ _)) h
  exact bothSubZero z (needZero next)

def passOne {x y : Term n} (h : Proof Δ (.eq x .one)) :
    Proof Δ (.eq (requireOne x y) y) := by
  have l := (mapTwo .sub h (.refl .one)).eqTrans (diffSelf _)
  have r := (mapTwo .sub (.refl .one) h).eqTrans (diffSelf _)
  exact (mapThree .ifZero l (.refl _) (.refl .zero)).eqTrans ((zeroBranch _ _).eqTrans
    ((mapThree .ifZero r (.refl y) (.refl .zero)).eqTrans (zeroBranch _ _)))

def firstEq {k : Nat} {u : Program k} {xs : Fin k → Term n} {x : Term n}
    (h : Proof Δ (.eq (.app u xs) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ (pred.apply₁ u)) xs) (hd x)) :=
  unaryComp .leftCode _ xs (unaryComp .pred _ xs h)

def moreEq {k : Nat} {u : Program k} {xs : Fin k → Term n} {x : Term n}
    (h : Proof Δ (.eq (.app u xs) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ (pred.apply₁ u)) xs) (tl x)) :=
  unaryComp .rightCode _ xs (unaryComp .pred _ xs h)

def headEq (x t : Term n) : Proof Δ (.eq (hd (.binary .nodeCode x t)) x) :=
  (mapOne .leftCode ((mapOne .pred (nodeEq _ _)).eqTrans (predSucc _))).eqTrans (pairFields.left _ _)

def tailEq (x t : Term n) : Proof Δ (.eq (tl (.binary .nodeCode x t)) t) :=
  (mapOne .rightCode ((mapOne .pred (nodeEq _ _)).eqTrans (predSucc _))).eqTrans (pairFields.right _ _)

variable (test : Program 3)

def next (x l a b : Term n) :=
  Term.ternary .ifZero a .zero (.ternary .ifZero b .zero
    (requireOne (.ternary test x (hd a) (hd b)) (pack l (tl a) (tl b))))

def expandEq (x l a b : Term n) : Proof Δ (.eq
    (.binary (expand test) (.binary .pairCode a b) (.binary .nodeCode x l)) (next test x l a b)) := by
  let xs : Fin 2 → Term n := Fin.cases (.binary .pairCode a b)
    (Fin.cases (.binary .nodeCode x l) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) xs) (.binary .pairCode a b)) := .equation (.proj 0 xs)
  have q : Proof Δ (.eq (.app (.proj 1) xs) (.binary .nodeCode x l)) := .equation (.proj 1 xs)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  have u := (unaryComp .leftCode _ xs p).eqTrans (pairFields.left _ _)
  have v := (unaryComp .rightCode _ xs p).eqTrans (pairFields.right _ _)
  have row := ternaryComp test _ _ _ xs ((firstEq q).eqTrans (headEq x l)) (firstEq u) (firstEq v)
  have out := packEq ((moreEq q).eqTrans (tailEq x l)) (moreEq u) (moreEq v)
  refine ternaryComp .ifZero _ _ _ xs u z (ternaryComp .ifZero _ _ _ xs v z ?_)
  exact (gateEquation _ _ _ xs row (oneEq xs)).eqTrans
    (mapThree .ifZero (.refl _) (mapThree .ifZero (.refl _) out (.refl _)) (.refl _))

def stepEq (x l a b : Term n) : Proof Δ (.eq
    (.unary (scriptStep (expand test)) (pack (.binary .nodeCode x l) a b)) (next test x l a b)) := by
  let t := Term.binary .nodeCode x l
  let p := Term.binary .pairCode a b
  have pos := (predSucc (Δ := Δ) (.binary .nodeCode p t)).eqTrans (nodeEq _ _)
  exact (openStep _ _).eqTrans ((mapThree .ifZero pos (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapTwo (expand test) (frontNode p t) (restNode p t)).eqTrans
      (expandEq _ _ _ _ _))))

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
