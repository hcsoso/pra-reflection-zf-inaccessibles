import TimeTravelZF.TripAgreementZip

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def orRight {m : Nat} {p q : Program m} {ys : Fin m → Term n}
    (h : Proof Δ (.eq (.app q ys) .one)) : Proof Δ (.eq (.app (orP p q) ys) .one) :=
  Orient.split (.eq (.app p ys) .one) (Orient.selectYes assumeEq (oneEq ys))
    (Orient.selectNo (.logical (.premise .zero)) (PRA.under _ h))

def direct (h : Proof Δ (mem g (pair i j))) : Proof Δ (passes glue (pair i j) g) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases g Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  exact Orient.selectYes (orRight ((binaryComp Lists.member _ _ ys q
    (binaryComp .pairCode _ _ ys l r)).eqTrans h)) (oneEq ys)

def reverse (h : Proof Δ (mem g (pair i j))) : Proof Δ (passes glue (pair j i) g) := by
  let ys : Fin 2 → Term n := Fin.cases (pair j i) (Fin.cases g Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair j i)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) g) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  exact orRight ((binaryComp Lists.member _ _ ys q (binaryComp .pairCode _ _ ys r l)).eqTrans h)

def connect (a : Proof Δ (mem g (pair i k))) (b : Proof Δ (mem g (pair k j))) :
    Proof Δ (passes bridge (pair i j) (pair k g)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i j) (Fin.cases (pair k g) Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i j)) := .equation (.proj 0 ys)
  have q : Proof Δ (.eq (.app (.proj 1) ys) (pair k g)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .leftCode _ ys q).eqTrans (pairFields.left _ _)
  have es := (unaryComp .rightCode _ ys q).eqTrans (pairFields.right _ _)
  exact orRight (Orient.selectYes
    ((binaryComp Lists.member _ _ ys es (binaryComp .pairCode _ _ ys l mid)).eqTrans a)
    ((binaryComp Lists.member _ _ ys es (binaryComp .pairCode _ _ ys mid r)).eqTrans b))

def continueAt (h : Proof Δ (invariant d g i j k)) (m : Term n) :
    Proof Δ (invariant d g i j (plus k m)) := by
  let A := invariant (rise d) (rise g) (rise i) (rise j) (plus (rise k) (.var 0))
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,invariant,Internal.lower,mem,Grid.stages,plus,pair,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
        (changeMem (mapTwo (.recNat Grid.base Grid.step) (addZero _) (.refl _)) (.conjRight (.conjRight h))))
    · simp only [A,invariant,Internal.lower,mem,Grid.stages,plus,pair,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      have step := Grid.preserve (rise d) (rise g) (rise i) (rise j) (plus (rise k) (.var 0))
        (Δ := A :: Δ.map (Formula.rename Fin.succ)) (.logical (.premise .zero))
      exact .conjIntro (.conjLeft step) (.conjIntro (.conjLeft (.conjRight step))
        (changeMem (mapTwo (.recNat Grid.base Grid.step) (addSucc _ _) (.refl _)) (.conjRight (.conjRight step))))
  simpa only [A,invariant,Internal.lower,mem,Grid.stages,plus,pair,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim m all

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
