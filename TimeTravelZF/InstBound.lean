import TimeTravelZF.InstanceTree

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan Rename

variable {a b x y h i d k r : Term n}

def strip (e : Proof Δ (Internal.lower (.unary .succ x) (.unary .succ y))) :
    Proof Δ (Internal.lower x y) :=
  replaceBound (predSucc _) (.refl _) (prevAllowance e)

def indexEq (x i : Term n) : Proof Δ (.eq (.binary instantiateIndex x i)
    (.ternary .ifZero x i (.unary .pred x))) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases i Fin.elim0)
  have u : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  exact ternaryComp .ifZero _ (.proj 1) _ xs u (.equation (.proj 1 xs)) (unaryComp .pred _ xs u)

def indexBound (old : Proof Δ (Internal.lower d x))
    (slot : Proof Δ (Internal.lower d (.unary .succ (.binary .add h i)))) :
    Proof Δ (Internal.lower d (.unary .succ (.ternary (underBinders instantiateIndex) x h i))) := by
  refine casesOf (P := Internal.lower x h) (Q := upper x h) (Internal.compare x h) ?_ ?_
  · let Γ := Internal.lower x h :: Δ
    have u : Proof Γ (Internal.lower x h) := assumeEq
    let z := Term.binary .sub x h
    have e := (freeSlot instantiateIndex i u).eqTrans (mapTwo .add (.refl h) (indexEq z i))
    refine casesOf (P := .eq z .zero) (Q := .eq z (.unary .succ (.unary .pred z))) (zeroCases z) ?_ ?_
    · have f : Proof (.eq z .zero :: Γ) (.eq z .zero) := assumeEq
      have eq := (PRA.under _ e).eqTrans (mapTwo .add (.refl h)
        ((mapThree .ifZero f (.refl i) (.refl (.unary .pred z))).eqTrans (zeroBranch _ _)))
      exact replaceBound (.refl _) (mapOne .succ eq.symmEq) (PRA.under _ (PRA.under _ slot))
    · have f : Proof (.eq z (.unary .succ (.unary .pred z)) :: Γ)
          (.eq z (.unary .succ (.unary .pred z))) := assumeEq
      have eq := (PRA.under _ e).eqTrans (mapTwo .add (.refl h)
        ((mapThree .ifZero f (.refl i) (.refl (.unary .pred z))).eqTrans (succBranch _ _ _)))
      have v := (mapOne .succ eq).eqTrans ((addSucc _ _).symmEq.eqTrans
        ((mapTwo .add (.refl h) f.symmEq).eqTrans (PRA.under _ u)))
      exact replaceBound (.refl _) v.symmEq (PRA.under _ (PRA.under _ old))
  · have u : Proof (upper x h :: Δ) (upper x h) := assumeEq
    have v := extendBound (withinPrev (PRA.under (upper x h) slot)) (fitOfGap (Proof.refl (.binary .add h i)))
    exact replaceBound (.refl _) (mapOne .succ (fixedSlot instantiateIndex i u).symmEq)
      (extendBound v (PairRange.strictBound u))

def limit (k r : Term n) := Term.binary .add (depth k r) (.unary .rightCode k)
def allowed (d k r : Term n) := Internal.lower d (.unary .succ (limit k r))

def atomScope (j : Nat) (lt : j < 2) (x y r k d : Term n)
    (slot : Proof Δ (allowed d k r)) (ok : Proof Δ (fitsAt (.unary .succ d) (joinCode j x y))) :
    Proof Δ (fitsAt d (Rename.entry instantiateIndex (joinCode j x y) r k)) := by
  have old := strip (strip (slotBound (d := .unary .succ d) (x := atomWidth x y)
    (liveEq (scopeOpen _ _ _ (atomArity j lt x y)) ok)))
  have m := maxBounds (Δ := Δ) x y
  have l := indexBound (extendBound old (Proof.conjLeft m)) slot
  have u := indexBound (extendBound old (Proof.conjRight m)) slot
  have pos := positiveOf (extendBound l (incBound (fitOfGap (zeroAdd _))))
  have restore := Proof.impElim (zeroCases d) pos
  have bound := incBound (replaceBound restore.symmEq (.refl _)
    (incBound (capMax (prevAllowance l) (prevAllowance u))))
  have eq := (mapOne ArityProgram.setArity (atAtom (Δ := Δ) instantiateIndex j lt x y r k)).eqTrans
    (atomArity j lt _ _)
  exact liveEq (scopeOpen d _ _ eq).symmEq (scopedBy (.succNotZero _) bound)

end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
