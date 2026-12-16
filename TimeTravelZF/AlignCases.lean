import TimeTravelZF.ClauseApplications

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Align
open Script.Scan ZF.Bisimulation
open TreeScan.Compare (aligned)

variable {s t : Program 2} {x y a b u v i j d k r w : Term n}

def equal (h : Proof Δ (.eq a b)) : Proof Δ (aligned x y a b) :=
  .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))

def direct (ha : Proof Δ (.eq x a)) (hb : Proof Δ (.eq y b)) : Proof Δ (aligned x y a b) :=
  .impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero))
    (PRA.under _ (PRA.under _ (.conjIntro ha hb))))))

def reverse (ha : Proof Δ (.eq y a)) (hb : Proof Δ (.eq x b)) : Proof Δ (aligned x y a b) :=
  .impIntro (.impIntro (PRA.under _ (PRA.under _ (.conjIntro ha hb))))

def cases {R : Formula n} (h : Proof Δ (aligned x y a b))
    (e : Proof (Formula.eq a b :: Δ) R)
    (f : Proof (Formula.conj (.eq x a) (.eq y b) :: Δ) R)
    (g : Proof (Formula.conj (.eq y a) (.eq x b) :: Δ) R) : Proof Δ R := by
  let P := Formula.eq a b
  let Q := Formula.conj (.eq x a) (.eq y b)
  let S := Formula.conj (.eq y a) (.eq x b)
  have q : Proof Δ (.imp Q R) := .impIntro f
  have z : Proof Δ (.imp S R) := .impIntro g
  refine Orient.split P e ?_
  have tail := Proof.impElim (PRA.under P.neg h) (.logical (.premise .zero))
  exact casesOf (P := Q) (Q := S) tail
    (.impElim (PRA.under _ (PRA.under _ q)) (.logical (.premise .zero)))
    (.impElim (PRA.under _ (PRA.under _ z)) (.logical (.premise .zero)))

def pair (x y a b : Term n) :
    Proof (Formula.conj (.eq x a) (.eq y b) :: Δ) (.conj (.eq x a) (.eq y b)) :=
  .logical (.premise .zero)

def swap (h : Proof Δ (aligned x y a b)) : Proof Δ (aligned x y b a) :=
  cases h (equal (Proof.symmEq assumeEq))
    (reverse (.conjRight (pair _ _ _ _)) (.conjLeft (pair _ _ _ _)))
    (direct (.conjRight (pair _ _ _ _)) (.conjLeft (pair _ _ _ _)))

def move (hx : Proof Δ (.eq x i)) (hy : Proof Δ (.eq y j))
    (ha : Proof Δ (.eq a u)) (hb : Proof Δ (.eq b v)) (h : Proof Δ (aligned x y a b)) :
    Proof Δ (aligned i j u v) := by
  refine cases h (equal ((PRA.under _ ha.symmEq).eqTrans (assumeEq.eqTrans (PRA.under _ hb)))) ?_ ?_
  · have e := pair (Δ := Δ) x y a b
    exact direct ((PRA.under _ hx.symmEq).eqTrans ((Proof.conjLeft e).eqTrans (PRA.under _ ha)))
      ((PRA.under _ hy.symmEq).eqTrans ((Proof.conjRight e).eqTrans (PRA.under _ hb)))
  · have e := pair (Δ := Δ) y x a b
    exact reverse ((PRA.under _ hy.symmEq).eqTrans ((Proof.conjLeft e).eqTrans (PRA.under _ ha)))
      ((PRA.under _ hx.symmEq).eqTrans ((Proof.conjRight e).eqTrans (PRA.under _ hb)))

def plus (d : Term n) (h : Proof Δ (aligned x y a b)) :
    Proof Δ (aligned (.binary .add d x) (.binary .add d y) (.binary .add d a) (.binary .add d b)) :=
  cases h (equal (mapTwo .add (.refl d) assumeEq))
    (direct (mapTwo .add (.refl _) (.conjLeft (pair _ _ _ _)))
      (mapTwo .add (.refl _) (.conjRight (pair _ _ _ _))))
    (reverse (mapTwo .add (.refl _) (.conjLeft (pair _ _ _ _)))
      (mapTwo .add (.refl _) (.conjRight (pair _ _ _ _))))

end TreeScan.Align
end TimeTravelZF.Aux.Replay.Numeric.Internal
