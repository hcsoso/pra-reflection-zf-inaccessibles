import TimeTravelZF.TripMarker

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def shift (g k : Term n) := Term.binary shiftSlots g k
def plus (k x : Term n) := Term.binary .add k x

def shiftStep : Program 3 :=
  nodeCode.apply₂ ((add.apply₂ (.proj 1) (.proj 0)).apply₂ (.proj 0) (.proj 2)) (.proj 1)

def shiftNil (k : Term n) : Proof Δ (.eq (shift .zero k) .zero) :=
  (foldNil (.zero 1) shiftStep k).eqTrans (.equation (.zero _))

def shiftCons (x g k : Term n) :
    Proof Δ (.eq (shift (push x g) k) (push (plus k x) (shift g k))) := by
  let ys := input x (shift g k) k
  let zs : Fin 2 → Term n := Fin.cases x (Fin.cases k Fin.elim0)
  let op : Program 2 := add.apply₂ (.proj 1) (.proj 0)
  have h := (binaryComp (Δ := Δ) op (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))).eqTrans
    (binaryComp .add (.proj 1) (.proj 0) zs (.equation (.proj 1 zs)) (.equation (.proj 0 zs)))
  exact (foldCons (.zero 1) shiftStep x g k).eqTrans
    (binaryComp .nodeCode _ (.proj 1) ys h (.equation (.proj 1 ys)))

def shiftLaw : Law where
  claim g x k := .conj (.eq (size (shift g k)) (size g))
    (.eq (shift (snoc g x) k) (snoc (shift g k) (plus k x)))
  free _ _ _ := .conj (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [size,snoc,push,shift,plus,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary]

def shiftRules : shiftLaw.Rules where
  nil := by
    intro m Γ x k
    have nil := shiftNil (Δ := Γ) k
    have e := (mapTwo Batch.extend (.refl (push (plus k x) .zero)) nil).eqTrans (snocNil _)
    exact .conjIntro (mapOne Lists.size nil)
      ((mapTwo shiftSlots (snocNil x) (.refl _)).eqTrans ((shiftCons _ _ _).eqTrans
        ((mapTwo .nodeCode (.refl _) nil).eqTrans e.symmEq)))
  cons := by
    intro m Γ y g x k ih
    have len : Proof Γ (.eq (size (shift g k)) (size g)) := .conjLeft ih
    have last : Proof Γ (.eq (shift (snoc g x) k) (snoc (shift g k) (plus k x))) := .conjRight ih
    have e := shiftCons (Δ := Γ) y g k
    have r := (mapTwo Batch.extend (.refl (push (plus k x) .zero)) e).eqTrans (snocCons _ _ _)
    exact .conjIntro ((mapOne Lists.size e).eqTrans ((sizeCons _ _).eqTrans
      ((mapOne .succ len).eqTrans (sizeCons _ _).symmEq)))
      ((mapTwo shiftSlots (snocCons y g x) (.refl _)).eqTrans ((shiftCons _ _ _).eqTrans
        ((mapTwo .nodeCode (.refl _) last).eqTrans r.symmEq)))

def shiftedHistory (g x k : Term n) :
    Proof Δ (.conj (.eq (size (shift g k)) (size g))
      (.eq (shift (snoc g x) k) (snoc (shift g k) (plus k x)))) :=
  shiftLaw.prove shiftRules g x k

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
