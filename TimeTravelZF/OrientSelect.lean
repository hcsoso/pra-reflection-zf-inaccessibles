import TimeTravelZF.MatrixBinderStep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Orient
open Script.Scan Lowering Single ZF.Bisimulation

variable {m : Nat} {xs : Fin m → Term n} {u v p f : Program m}
variable {q : Program 3} {x y a b g d l r : Term n}

def split (P : Formula n) {R : Formula n} (yes : Proof (P :: Δ) R) (no : Proof (P.neg :: Δ) R) :
    Proof Δ R :=
  casesOf (Q := P.neg) (.impIntro (.logical (.premise .zero))) yes no

def selectYes (h : Proof Δ (.eq (.app p xs) .one)) (ok : Proof Δ (.eq (.app u xs) x)) :
    Proof Δ (.eq (.app (ifOne p u v) xs) x) :=
  skipLt 1 0 _ h (takeLt 1 _ h ok)

def selectNo (h : Proof Δ (Formula.eq (.app p xs) .one).neg)
    (ok : Proof Δ (.eq (.app v xs) x)) :
    Proof Δ (.eq (.app (ifOne p u v) xs) x) := by
  let t := Term.app p xs
  refine casesOf (P := .eq t .zero) (Q := .eq t (.unary .succ (.unary .pred t))) (zeroCases t) ?_ ?_
  · exact takeLt 0 _ assumeEq (PRA.under _ ok)
  · let P := Formula.eq t (.unary .succ (.unary .pred t))
    have e : Proof (P :: Δ) P := assumeEq
    have live : Proof (P :: Δ) (nonzeroTerm (.unary .pred t)) :=
      .impIntro (.impElim (PRA.under _ (PRA.under P h))
        ((PRA.under _ e).eqTrans (mapOne .succ assumeEq)))
    have two := e.eqTrans (mapOne .succ (.impElim (zeroCases _) live))
    have z := Commute.boundZero (Δ := P :: Δ) (incBound (incBound (fitOfGap (zeroAdd (.unary .pred (.unary .pred t))))))
    have lo := (binaryComp .sub _ _ xs (numeralEquation xs 1) e).eqTrans
      (Commute.boundZero (incBound (fitOfGap (zeroAdd _))))
    have hi := (binaryComp .sub _ _ xs (numeralEquation xs 2) two).eqTrans z
    exact takeZero _ _ _ xs lo (takeZero _ _ _ xs hi (PRA.under P ok))

def equalEq (hx : Proof Δ (.eq (.app u xs) x)) (hy : Proof Δ (.eq (.app v xs) y)) :
    Proof Δ (.eq (.app (equalP u v) xs) (compareHead x y .zero)) := by
  have z := numeralEquation (Δ := Δ) xs 0
  exact ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs hy hx)
    (ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs hx hy) (numeralEquation xs 1) z) z

def equalYes (hx : Proof Δ (.eq (.app u xs) x)) (hy : Proof Δ (.eq (.app v xs) x)) :
    Proof Δ (.eq (.app (equalP u v) xs) .one) := by
  have z := diffSelf (Δ := Δ) x
  exact (equalEq hx hy).eqTrans ((mapThree .ifZero z
    ((mapThree .ifZero z (.refl .one) (.refl .zero)).eqTrans (zeroBranch _ _))
    (.refl .zero)).eqTrans (zeroBranch _ _))

def equalNo (hx : Proof Δ (.eq (.app u xs) x)) (hy : Proof Δ (.eq (.app v xs) y))
    (ne : Proof Δ (Formula.eq x y).neg) :
    Proof Δ (Formula.eq (.app (equalP u v) xs) .one).neg := by
  refine .impIntro (.impElim (PRA.under _ ne) ?_)
  exact headOrTail (h := x) (a := y) (b := .zero)
    ((PRA.under _ (equalEq hx hy).symmEq).eqTrans assumeEq)
    (.impIntro assumeEq) (.impIntro (.absurd (.impElim (.succNotZero .zero) (Proof.symmEq assumeEq))))

end TreeScan.Orient
end TimeTravelZF.Aux.Replay.Numeric.Internal
