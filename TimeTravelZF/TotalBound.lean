import TimeTravelZF.TotalPeak

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

def popBound (t : Term n) : Proof Δ (Internal.lower (peak t) (peak (pop t))) := by
  refine onList t ?_ ?_
  · have e : Proof (.eq t .zero :: Δ) (.eq t .zero) := assumeEq
    exact fitOfGap ((addZero _).eqTrans (peakMap
      (((popMap e).eqTrans popZero).eqTrans e.symmEq)))
  · have e := PairRange.nonempty (Δ := nonzeroTerm t :: Δ) (x := t) (.logical (.premise .zero))
    exact replaceBound (peakMap e) (peakMap ((popMap e.symmEq).eqTrans
      (popNode (hd t) (tl t))).symmEq) (tailBound (hd t) (tl t))

def suffixBound (t i : Term n) :
    Proof Δ (Internal.lower (peak t) (peak (.binary Lists.drop i t))) := by
  let a := peak (rise t)
  let b := peak (.binary Lists.drop (.var 0) (rise t))
  let l := Term.binary .add b (.binary .sub a b)
  have h : Proof Δ ((Formula.eq l a).instantiate i) := by
    refine eqInd l a i ?_ ?_
    · simp only [l, a, b, peak, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary,
        Term.subst_zero, Term.subst, Fin.cases_zero]
      exact fitOfGap ((addZero _).eqTrans (peakMap (dropZero _)))
    · simp only [l, a, b, peak, atSuccessor, stepRise, Formula.subst, Term.subst_binary,
        Term.subst_zero, Term.subst, Fin.cases_zero]
      exact extendBound (y := b) assumeEq
        (replaceBound (.refl _) (peakMap (dropNext _ _).symmEq) (popBound _))
  simpa only [l, a, b, peak, Internal.lower, Formula.instantiate, dropRise, Formula.subst,
    Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero] using h

def getBound (t i : Term n) : Proof Δ (Internal.lower (peak t) (get t i)) := by
  let u := Term.binary Lists.drop i t
  refine onList u ?_ ?_
  · have e : Proof (.eq u .zero :: Δ) (.eq u .zero) := assumeEq
    exact replaceBound (.refl _) (atSuffix e).symmEq (fitOfGap (zeroAdd (peak t)))
  · have e := PairRange.nonempty (Δ := nonzeroTerm u :: Δ) (x := u) (.logical (.premise .zero))
    exact extendBound (suffixBound t i)
      (replaceBound (peakMap e) (atCons e.symmEq).symmEq (headBound (hd u) (tl u)))

def everyIndex (h : Proof Δ (live d t)) (i : Term n) :
    Proof Δ (Internal.lower d (.unary .succ (get t i))) :=
  extendBound h (incBound (getBound t i))

def enlarge (ok : Proof Δ (live d t)) (le : Proof Δ (Internal.lower x d)) :
    Proof Δ (live x t) := extendBound le ok

def objectEq (w i : Term n) :
    Proof Δ (.eq (.binary objectAt w i)
      (get (.unary .leftCode (.unary bindings w)) i)) := by
  let xs : Fin 2 → Term n := Fin.cases w (Fin.cases i Fin.elim0)
  exact binaryComp getDefault _ (.proj 1) xs
    (unaryComp .leftCode _ xs (unaryComp bindings _ xs (.equation (.proj 0 xs))))
    (.equation (.proj 1 xs))

def objectBound {w : Term n} (h : Proof Δ (live d (.unary .leftCode (.unary bindings w))))
    (i : Term n) : Proof Δ (Internal.lower d (.unary .succ (.binary objectAt w i))) :=
  replaceBound (.refl _) (mapOne .succ (objectEq w i).symmEq) (everyIndex h i)

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
