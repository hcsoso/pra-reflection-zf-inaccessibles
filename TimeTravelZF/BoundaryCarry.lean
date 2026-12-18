import TimeTravelZF.BoundaryShift
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Paste
open Travel View Journey
variable {z d u v w m r l g : Term n}

def clip (x c : Term n) :
    Proof Δ (.eq (clipped (.unary .succ x) (.unary .succ c)) (.unary .succ (clipped x c))) := by
  let d := Term.binary .sub c x
  have e := subBoth (Δ := Δ) c x
  refine casesOf (P := .eq d .zero) (Q := .eq d (.unary .succ (.unary .pred d)))
    (zeroCases d) ?_ ?_
  · have h : Proof (.eq d .zero :: Δ) (.eq d .zero) := assumeEq
    have l := (mapThree .ifZero ((PRA.under _ e).eqTrans h) (.refl (.unary .succ c))
      (.refl (.unary .succ x))).eqTrans (zeroBranch _ _)
    have r := (mapThree .ifZero h (.refl c) (.refl x)).eqTrans (zeroBranch _ _)
    exact l.eqTrans (mapOne .succ r.symmEq)
  · let P := Formula.eq d (.unary .succ (.unary .pred d))
    have h : Proof (P :: Δ) P := assumeEq
    have l := (mapThree .ifZero ((PRA.under _ e).eqTrans h) (.refl (.unary .succ c))
      (.refl (.unary .succ x))).eqTrans (succBranch _ _ _)
    have r := (mapThree .ifZero h (.refl c) (.refl x)).eqTrans (succBranch _ _ _)
    exact l.eqTrans (mapOne .succ r.symmEq)

def carryAt (a k c : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.carry 0) (Journey.lifted a) (pair k (.unary .succ c)))
      (.binary liftDot (Travel.copy a k c) .zero)) := by
  let xs : Fin 2 → Term n := Fin.cases (Journey.lifted a) (Fin.cases (pair k (.unary .succ c)) Fin.elim0)
  have d : Proof Δ (.eq (.app (.proj 0) xs) (Journey.lifted a)) := .equation (.proj 0 xs)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (pair k (.unary .succ c))) := .equation (.proj 1 xs)
  have rest := Target.right d
  have tail := Target.right rest
  have info := Target.right tail
  have amount := Target.left info
  have limit := Target.right p
  have gap := binaryComp .sub _ _ xs limit amount
  have cut := (ternaryComp .ifZero _ _ _ xs gap limit amount).eqTrans (clip (credit a) c)
  have hist := (binaryComp (Machine.Trip.slots 0) _ _ xs (Target.right info)
    (Target.left p)).eqTrans (shiftList _ _)
  have out := binaryComp .pairCode _ _ xs (Target.left d)
    (binaryComp .pairCode _ _ xs (Target.left rest) (binaryComp .pairCode _ _ xs
      (Target.left tail) (binaryComp .pairCode _ _ xs cut hist)))
  exact out.eqTrans ((mapTwo liftDot (copyEq a k c) (.refl .zero)).eqTrans
    (liftEq _ _ _ _)).symmEq

def copiesLaw : Law where
  claim g k c := .eq (.binary (Machine.Trip.copies 0) (raised g) (pair k (.unary .succ c)))
    (raised (mapped carryDot g (pair k c)))
  free _ _ _ := .eq _ _
  subst := by
    intros
    simp only [raised,mapped,pair,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary]

def copiesRules : copiesLaw.Rules where
  nil := by
    intro n Γ k c
    have l := (mapTwo (Machine.Trip.copies 0) (mappedNil (Δ := Γ) liftDot .zero)
      (.refl (pair k (.unary .succ c)))).eqTrans (mappedNil _ _)
    have r := (mapTwo (Lists.transform liftDot) (mappedNil (Δ := Γ) carryDot (pair k c))
      (.refl .zero)).eqTrans (mappedNil _ _)
    exact l.eqTrans r.symmEq
  cons := by
    intro n Γ x g k c ih
    have l := (mapTwo (Machine.Trip.copies 0) (mappedCons (Δ := Γ) liftDot x g .zero)
      (.refl (pair k (.unary .succ c)))).eqTrans (mappedCons _ _ _ _)
    have r := (mapTwo (Lists.transform liftDot) (mappedCons (Δ := Γ) carryDot x g (pair k c))
      (.refl .zero)).eqTrans (mappedCons _ _ _ _)
    have head := (mapTwo (Machine.Trip.carry 0) (liftAny (Δ := Γ) x)
      (.refl (pair k (.unary .succ c)))).eqTrans (carryAt x k c)
    exact l.eqTrans ((mapTwo .nodeCode head ih).eqTrans r.symmEq)

def copies (g k : Term n) (pos : Proof Δ (nonzeroTerm (credit a))) :
    Proof Δ (.eq (.binary (Machine.Trip.copies 0) (raised g) (pair k (credit a)))
      (raised (mapped carryDot g (pair k (cap a))))) :=
  (mapTwo (Machine.Trip.copies 0) (.refl _) (mapTwo .pairCode (.refl _)
    (.impElim (zeroCases _) pos))).eqTrans (copiesLaw.prove copiesRules g k (cap a))
end Paste

end TimeTravelZF.Inaccessible.Deduction.Sequence
