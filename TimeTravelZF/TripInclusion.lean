import TimeTravelZF.TripInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def mem (g a : Term n) := Formula.eq (.binary Lists.member g a) .one
def sub (g a : Term n) := Formula.eq (.binary Lists.included g a) .one
def snoc (g a : Term n) := Term.binary Batch.extend (push a .zero) g
def snocNil (x : Term n) : Proof Δ (.eq (snoc .zero x) (push x .zero)) := extendNil _
def snocCons (y g x : Term n) : Proof Δ (.eq (snoc (push y g) x) (push y (snoc g x))) :=
  extendCons _ _ _

def hit : Program 3 := ifLt (.proj 0) (.proj 2) (.proj 1)
  (ifLt (.proj 2) (.proj 0) (.proj 1) (constNat 3 1))

def memCons (x g a : Term n) :
    Proof Δ (.eq (.binary Lists.member (push x g) a)
      (compareHead x a (.binary Lists.member g a))) := by
  let ys := input x (.binary Lists.member g a) a
  have h : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have v : Proof Δ (.eq (.app (.proj 1) ys) (.binary Lists.member g a)) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) a) := .equation (.proj 2 ys)
  exact (foldCons (.zero 1) hit x g a).eqTrans
    (ternaryComp .ifZero _ _ _ ys (binaryComp .sub _ _ ys f h)
      (ternaryComp .ifZero _ _ _ ys (binaryComp .sub _ _ ys h f) (oneEq ys) v) v)

def memHead (x g : Term n) : Proof Δ (mem (push x g) x) := by
  have eq := diffSelf (Δ := Δ) x
  exact (memCons x g x).eqTrans ((mapThree .ifZero eq
    ((mapThree .ifZero eq (.refl .one) (.refl _)).eqTrans (zeroBranch _ _))
    (.refl _)).eqTrans (zeroBranch _ _))

def memTail (x : Term n) (h : Proof Δ (mem a b)) : Proof Δ (mem (push x a) b) :=
  (memCons x a b).eqTrans ((mapThree .ifZero (.refl _)
    ((mapThree .ifZero (.refl _) (.refl .one) h).eqTrans (sameBranches _ _)) h).eqTrans
      (sameBranches _ _))

def gateStep : Program 3 :=
  ifOne (Lists.member.apply₂ (.proj 2) (.proj 0)) (.proj 1) (.zero 3)

def subNil (v : Term n) : Proof Δ (sub .zero v) :=
  (foldNil (constNat 1 1) gateStep v).eqTrans (oneEq (Fin.cases v Fin.elim0))

def subCons (h : Proof Δ (mem v x)) (tail : Proof Δ (sub a v)) :
    Proof Δ (sub (push x a) v) := by
  let ys := input x (.binary Lists.included a v) v
  have arg := binaryComp (Δ := Δ) Lists.member (.proj 2) (.proj 0) ys
    (.equation (.proj 2 ys)) (.equation (.proj 0 ys))
  exact (foldCons (constNat 1 1) gateStep x a v).eqTrans (Orient.selectYes (arg.eqTrans h)
    ((Proof.equation (.proj 1 ys)).eqTrans tail))

def uncons (h : Proof Δ (sub (push x a) v)) :
    Proof Δ (.conj (mem v x) (sub a v)) := by
  let ys := input x (.binary Lists.included a v) v
  have arg := binaryComp (Δ := Δ) Lists.member (.proj 2) (.proj 0) ys
    (.equation (.proj 2 ys)) (.equation (.proj 0 ys))
  have yes := (foldCons (constNat 1 1) gateStep x a v).symmEq.eqTrans h
  have head : Proof Δ (mem v x) := by
    refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
    have no : Proof ((mem v x).neg :: Δ) (mem v x).neg := .logical (.premise .zero)
    have miss : Proof ((mem v x).neg :: Δ)
        (Formula.eq (.app (Lists.member.apply₂ (.proj 2) (.proj 0)) ys) .one).neg :=
      .impIntro (.impElim (PRA.under _ no) ((PRA.under _ (PRA.under _ arg.symmEq)).eqTrans assumeEq))
    exact .absurd (.impElim (.succNotZero .zero) ((PRA.under _ yes.symmEq).eqTrans
      (Orient.selectNo (u := .proj 1) miss (.equation (.zero ys)))))
  exact .conjIntro head ((Orient.selectYes (v := .zero 3) (arg.eqTrans head)
    (Proof.equation (.proj 1 ys))).symmEq.eqTrans yes)

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
