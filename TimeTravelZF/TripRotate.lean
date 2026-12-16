import TimeTravelZF.TripInclusion

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def weakenLaw : Law where
  claim g a b := .imp (sub g a) (sub g (push b a))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by intros; simp only [sub,push,Formula.subst,Term.subst_binary,Term.subst_one]

def weakening : weakenLaw.Rules where
  nil _ _ := .impIntro (subNil _)
  cons := by
    intro k Γ x g a b ih
    have h := uncons (Δ := sub (push x g) a :: Γ) (x := x) (a := g) (v := a) assumeEq
    exact .impIntro (subCons (memTail b (.conjLeft h)) (.impElim (PRA.under _ ih) (.conjRight h)))

def weaken (x : Term n) (h : Proof Δ (sub a b)) : Proof Δ (sub a (push x b)) :=
  .impElim (weakenLaw.prove weakening a b x) h

def diagonalLaw : Law where
  claim g x _ := .conj (sub g g) (.conj (sub g (snoc g x)) (mem (snoc g x) x))
  free _ _ _ := .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by intros; simp only [sub,mem,snoc,push,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero]

def diagonalRules : diagonalLaw.Rules where
  nil x _ := .conjIntro (subNil _) (.conjIntro (subNil _)
    ((mapTwo Lists.member (snocNil x) (.refl _)).eqTrans (memHead _ _)))
  cons := by
    intro k Γ y g x z ih
    have pre : Proof Γ (sub g g) := .conjLeft ih
    have old : Proof Γ (sub g (snoc g x)) := .conjLeft (.conjRight ih)
    have last : Proof Γ (mem (snoc g x) x) := .conjRight (.conjRight ih)
    have step := snocCons (Δ := Γ) y g x
    exact .conjIntro (subCons (memHead _ _) (weaken y pre)) (.conjIntro
      ((mapTwo Lists.included (.refl _) step).eqTrans (subCons (memHead _ _) (weaken y old)))
      ((mapTwo Lists.member step (.refl _)).eqTrans (memTail y last)))

def appendLaw : Law where
  claim g v x := .imp (sub g v) (.imp (mem v x) (sub (snoc g x) v))
  free _ _ _ := .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))
  subst := by intros; simp only [sub,mem,snoc,push,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero]

def appendRules : appendLaw.Rules where
  nil v x := .impIntro (.impIntro ((mapTwo Lists.included (snocNil x) (.refl _)).eqTrans
    (subCons assumeEq (subNil _))))
  cons := by
    intro k Γ y g v x ih
    let D := mem v x :: sub (push y g) v :: Γ
    have h : Proof D (sub (push y g) v) := .logical (.premise (.succ .zero))
    have parts := uncons h
    have tail : Proof D (sub (snoc g x) v) :=
      .impElim (.impElim (PRA.under _ (PRA.under _ ih)) (.conjRight parts)) assumeEq
    exact .impIntro (.impIntro ((mapTwo Lists.included (snocCons y g x) (.refl _)).eqTrans
      (subCons (.conjLeft parts) tail)))

def sameSet (f : Proof Δ (sub a b)) (r : Proof Δ (sub b a)) :
    Proof Δ (.eq (.binary Lists.sameSet a b) .one) := by
  let ys := input a b .zero
  let zs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) b) := .equation (.proj 1 ys)
  have lhs := (binaryComp Lists.included _ _ ys p q).eqTrans f
  have rhs := (binaryComp Lists.included _ _ ys q p).eqTrans r
  let gate : Program 3 := ifOne (Lists.included.apply₂ (.proj 0) (.proj 1))
    (Lists.included.apply₂ (.proj 1) (.proj 0)) (.zero 3)
  exact (ternaryComp gate (.proj 0) (.proj 1) (.zero 2) zs
    (.equation (.proj 0 zs)) (.equation (.proj 1 zs)) (.equation (.zero zs))).eqTrans
      (Orient.selectYes lhs rhs)

def rotate (g x : Term n) :
    Proof Δ (.eq (.binary Lists.sameSet (snoc g x) (push x g)) .one) := by
  have d := diagonalLaw.prove (Δ := Δ) diagonalRules g x .zero
  have forward := appendLaw.prove (Δ := Δ) appendRules g (push x g) x
  exact sameSet (.impElim (.impElim forward (weaken x (.conjLeft d))) (memHead _ _))
    (subCons (.conjRight (.conjRight d)) (.conjLeft (.conjRight d)))

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
