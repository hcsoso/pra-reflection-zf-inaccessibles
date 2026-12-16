import TimeTravelZF.ScanRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

def scopeStep : Program 3 :=
  ifZero.apply₃ (scopedZF.apply₂ (.proj 2) (.proj 0)) (.zero 3) (.proj 1)

def contextScope := Lists.fold (constNat 1 1) scopeStep

def frameScope : Program 1 :=
  contextScope.apply₂ (rightCode.apply₁ rightCode) (leftCode.apply₁ rightCode)

def frame (p d l : Term n) := Term.binary .pairCode p (.binary .pairCode d l)

def inScope (d l : Term n) := nonzeroTerm (.binary contextScope l d)

def nilScope (d : Term n) : Proof Δ (inScope d .zero) := by
  let xs : Fin 1 → Term n := Fin.cases d Fin.elim0
  have e := (foldNil (Δ := Δ) (constNat 1 1) scopeStep d).eqTrans (oneEq xs)
  exact liveEq e.symmEq (.succNotZero .zero)

def scopeEq (d x l : Term n) : Proof Δ (.eq (.binary contextScope (.binary .nodeCode x l) d)
    (.ternary .ifZero (.binary scopedZF d x) .zero (.binary contextScope l d))) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases (.binary contextScope l d) (Fin.cases d Fin.elim0))
  exact (foldCons _ _ _ _ _).eqTrans (ternaryComp .ifZero _ (.zero 3) (.proj 1) xs
    (binaryComp scopedZF (.proj 2) (.proj 0) xs (.equation (.proj 2 xs)) (.equation (.proj 0 xs)))
    (.equation (.zero xs)) (.equation (.proj 1 xs)))

def scopeCons {d x l : Term n} (a : Proof Δ (nonzeroTerm (.binary scopedZF d x)))
    (b : Proof Δ (inScope d l)) : Proof Δ (inScope d (.binary .nodeCode x l)) :=
  liveEq ((scopeEq _ _ _).eqTrans (passLive a)).symmEq b

def scopeSplit {d x l : Term n} (h : Proof Δ (inScope d (.binary .nodeCode x l))) :
    Proof Δ (.conj (nonzeroTerm (.binary scopedZF d x)) (inScope d l)) := by
  have a := liveEq (scopeEq d x l) h
  have ok := needLive a
  exact .conjIntro ok (liveEq (passLive ok) a)

def frameEq (p d l : Term n) :
    Proof Δ (.eq (.unary frameScope (frame p d l)) (.binary contextScope l d)) := by
  let xs : Fin 1 → Term n := Fin.cases (frame p d l) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode xs) (.binary .pairCode d l)) := pairFields.right _ _
  exact binaryComp contextScope _ _ xs
    ((unaryComp .rightCode _ xs e).eqTrans (pairFields.right _ _))
    ((unaryComp .leftCode _ xs e).eqTrans (pairFields.left _ _))

def guarded (test : Program 3) :=
  ifZero.apply₃ (frameScope.apply₁ (.proj 0)) (constNat 3 1) test

variable (test : Program 3) {x v w : Term n}

def guardEq (x v w : Term n) : Proof Δ (.eq (.ternary (guarded test) x v w)
    (.ternary .ifZero (.unary frameScope x) .one (.ternary test x v w))) := by
  let xs : Fin 3 → Term n := Fin.cases x (Fin.cases v (Fin.cases w Fin.elim0))
  exact ternaryComp .ifZero _ _ test xs
    (unaryComp frameScope (.proj 0) xs (.equation (.proj 0 xs))) (oneEq xs) (.refl _)

def guardOpen (ok : Proof Δ (nonzeroTerm (.unary frameScope x))) :
    Proof Δ (.eq (.ternary (guarded test) x v w) (.ternary test x v w)) :=
  (guardEq _ _ _ _).eqTrans ((mapThree .ifZero (.impElim (zeroCases _) ok)
    (.refl _) (.refl _)).eqTrans (succBranch _ _ _))

def guardIntro (h : Proof (nonzeroTerm (.unary frameScope x) :: Δ)
    (.eq (.ternary test x v w) .one)) : Proof Δ (.eq (.ternary (guarded test) x v w) .one) := by
  let P := Formula.eq (.unary frameScope x) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · exact (guardEq _ _ _ _).eqTrans ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _))
  · exact (guardOpen test (.logical (.premise .zero))).eqTrans h

def guardElim {p d l : Term n} (ok : Proof Δ (inScope d l))
    (h : Proof Δ (.eq (.ternary (guarded test) (frame p d l) v w) .one)) :
    Proof Δ (.eq (.ternary test (frame p d l) v w) .one) :=
  (guardOpen test (liveEq (frameEq p d l).symmEq ok)).symmEq.eqTrans h

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
