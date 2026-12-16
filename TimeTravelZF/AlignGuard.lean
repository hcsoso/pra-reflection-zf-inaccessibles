import TimeTravelZF.AlignSchema

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Align
open Script.Scan ZF.Bisimulation
open TreeScan.Compare (aligned)

variable {s t : Program 2} {x y a b u v i j d k r w : Term n}

open Commute (delta deltaP deltaEq deltaIntro deltaElim addZeros splitZeros)

def matchesPair (x y a b : Term n) := Term.binary .add (delta x a) (delta y b)
def test (x y a b : Term n) := Term.ternary .ifZero (delta a b) .zero
  (.ternary .ifZero (matchesPair x y a b) .zero (matchesPair y x a b))

def pairIntro (p : Proof Δ (.conj (.eq x a) (.eq y b))) :
    Proof Δ (.eq (matchesPair x y a b) .zero) :=
  addZeros (deltaIntro (.conjLeft p)) (deltaIntro (.conjRight p))

def pairElim (p : Proof Δ (.eq (matchesPair x y a b) .zero)) :
    Proof Δ (.conj (.eq x a) (.eq y b)) :=
  .conjIntro (deltaElim (.conjLeft (splitZeros p))) (deltaElim (.conjRight (splitZeros p)))

def intro (h : Proof Δ (aligned x y a b)) : Proof Δ (.eq (test x y a b) .zero) := by
  refine cases h ?_ ?_ ?_
  · exact (mapThree .ifZero (deltaIntro assumeEq) (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
  · have e := pairIntro (pair (Δ := Δ) x y a b)
    have inner := (mapThree .ifZero e (.refl .zero) (.refl (matchesPair y x a b))).eqTrans
      (zeroBranch _ _)
    exact (mapThree .ifZero (.refl _) (.refl _) inner).eqTrans (sameBranches _ _)
  · have e := pairIntro (pair (Δ := Δ) y x a b)
    have inner := (mapThree .ifZero (.refl (matchesPair x y a b)) (.refl .zero) e).eqTrans
      (sameBranches _ _)
    exact (mapThree .ifZero (.refl _) (.refl _) inner).eqTrans (sameBranches _ _)

def elim (h : Proof Δ (.eq (test x y a b) .zero)) : Proof Δ (aligned x y a b) := by
  let P := (Formula.eq a b).neg
  let Q := (Formula.conj (.eq x a) (.eq y b)).neg
  have ne : Proof (P :: Δ) (nonzeroTerm (delta a b)) :=
    .impIntro (.impElim (.logical (.premise (.succ .zero))) (deltaElim assumeEq))
  have no : Proof (Q :: P :: Δ) (nonzeroTerm (matchesPair x y a b)) :=
    .impIntro (.impElim (.logical (.premise (.succ .zero))) (pairElim assumeEq))
  have e := (mapThree .ifZero (Proof.impElim (zeroCases _) no)
    (.refl .zero) (.refl (matchesPair y x a b))).eqTrans (succBranch _ _ _)
  have z := (mapThree .ifZero (Proof.impElim (zeroCases _) (PRA.under Q ne))
    (.refl .zero) e).eqTrans (succBranch _ _ _)
  exact .impIntro (.impIntro (pairElim (z.symmEq.eqTrans (PRA.under _ (PRA.under _ h)))))

def matchesP (x y a b : Program 1) := add.apply₂ (deltaP x a) (deltaP y b)
def testP (x y a b : Program 1) := ifZero.apply₃ (deltaP a b) (.zero 1)
  (ifZero.apply₃ (matchesP x y a b) (.zero 1) (matchesP y x a b))

def testEq {xs : Fin 1 → Term n} {p q f g : Program 1}
    (hx : Proof Δ (.eq (.app p xs) x)) (hy : Proof Δ (.eq (.app q xs) y))
    (ha : Proof Δ (.eq (.app f xs) a)) (hb : Proof Δ (.eq (.app g xs) b)) :
    Proof Δ (.eq (.app (testP p q f g) xs) (test x y a b)) := by
  have z : Proof Δ (.eq (.app (.zero 1) xs) .zero) := .equation (.zero xs)
  exact ternaryComp .ifZero _ _ _ xs (deltaEq ha hb) z
    (ternaryComp .ifZero _ _ _ xs (binaryComp .add _ _ xs (deltaEq hx ha) (deltaEq hy hb)) z
      (binaryComp .add _ _ xs (deltaEq hy ha) (deltaEq hx hb)))

end TreeScan.Align
end TimeTravelZF.Aux.Replay.Numeric.Internal
