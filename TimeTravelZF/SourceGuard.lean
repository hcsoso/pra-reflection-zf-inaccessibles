import TimeTravelZF.RenderNeg

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def between {x : Term n} (lo : Proof Δ (.eq (.binary .sub .one x) .zero))
    (hi : Proof Δ (nonzeroTerm (.binary .sub (.unary .succ .one) x))) :
    Proof Δ (.eq x .one) := by
  refine casesOf (P := Internal.lower .one x) (Q := upper .one x) (Internal.compare .one x) ?_ ?_
  · have le : Proof (Internal.lower .one x :: Δ) (Internal.lower .one x) := assumeEq
    exact ((mapTwo .add (.refl x) (PRA.under _ lo)).eqTrans (addZero x)).symmEq.eqTrans le
  · have gt : Proof (upper .one x :: Δ) (upper .one x) := assumeEq
    have bound := PairRange.strictBound gt
    exact .absurd (.impElim (PRA.under _ hi)
      ((mapTwo .sub (.refl _) bound.symmEq).eqTrans (subBound _ _)))

def oneGuard (x r : Term n) :=
  Term.ternary .ifZero (.binary .sub .one x)
    (.ternary .ifZero (.binary .sub (.unary .succ .one) x) .zero r) .zero

def oneGuardP (x r : Program 2) :=
  ifLt x (constNat 2 1) (.zero 2) (ifLt x (constNat 2 2) r (.zero 2))

def guardValue {xs : Fin 2 → Term n} {p q : Program 2} {x r : Term n}
    (a : Proof Δ (.eq (.app p xs) x)) (b : Proof Δ (.eq (.app q xs) r)) :
    Proof Δ (.eq (.app (oneGuardP p q) xs) (oneGuard x r)) := by
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  exact ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs (oneEq xs) a)
    (ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs (numeralEquation xs 2) a) z b) z

def guardFacts {x r : Term n} (h : Proof Δ (nonzeroTerm (oneGuard x r))) :
    Proof Δ (.conj (.eq x .one) (.eq (oneGuard x r) r)) := by
  have low := needZero h
  have pass := (mapThree .ifZero low (.refl (.ternary .ifZero
    (.binary .sub (.unary .succ .one) x) .zero r)) (.refl .zero)).eqTrans (zeroBranch _ _)
  have high := needLive (liveEq pass h)
  exact .conjIntro (between low high) (pass.eqTrans (passLive high))

def sourcePremises (p g : Term n) := Formula.conj (present g p) (present g (negCode p))

def clashBranch (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 0) (atFrame k p d g) t))) :
    Proof Δ (sourcePremises p g) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have a := paramEq (Δ := Δ) k p d g t
  have c := gammaEq (Δ := Δ) k p d g t
  have ar := unaryComp ArityProgram.setArity Source.param xs a
  have pos := binaryComp .contextMember Source.gammaP Source.param xs c a
  have neg := binaryComp .contextMember Source.gammaP _ xs c (fixedEq 2 a)
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have body := guardValue pos (guardValue neg tail)
  have value := ternaryComp .ifZero _ (.zero 2) _ xs ar (.equation (.zero xs)) body
  have checked := liveEq value live
  have first := liveEq (passLive (needLive checked)) checked
  have left := guardFacts first
  have right := guardFacts (liveEq (Proof.conjRight left) first)
  exact .conjIntro (.conjLeft left) (.conjLeft right)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
