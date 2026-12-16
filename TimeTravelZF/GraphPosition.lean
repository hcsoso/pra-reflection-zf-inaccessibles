import TimeTravelZF.GraphReflexive

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def popSize (g : Term n) :
    Proof Δ (.eq (size (pop g)) (.unary .pred (size g))) := by
  refine Env.onList g ?_ ?_
  · have e : Proof (.eq g .zero :: Δ) (.eq g .zero) := assumeEq
    have l := (mapOne Lists.size ((popMap e).eqTrans Env.popZero)).eqTrans sizeNil
    have r := (mapOne .pred ((mapOne Lists.size e).eqTrans sizeNil)).eqTrans predZero
    exact l.eqTrans r.symmEq
  · have e := PairRange.nonempty (Δ := nonzeroTerm g :: Δ) (x := g) (.logical (.premise .zero))
    have l := mapOne Lists.size ((popMap e.symmEq).eqTrans (popNode (hd g) (tl g)))
    have r := (mapOne .pred ((mapOne Lists.size e.symmEq).eqTrans
      (sizeCons (hd g) (tl g)))).eqTrans (predSucc _)
    exact l.eqTrans r.symmEq

def dropSize (g i : Term n) :
    Proof Δ (.eq (size (drop i g)) (.binary .sub (size g) i)) := by
  let l := size (drop (.var 0) (rise g))
  let r := Term.binary .sub (size (rise g)) (.var 0)
  have h : Proof Δ ((Formula.eq l r).instantiate i) := by
    refine eqInd l r i ?_ ?_
    · simp only [l,r,size,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (dropZero _)).eqTrans (subZero _).symmEq
    · simp only [l,r,size,drop,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (dropNext _ _)).eqTrans ((popSize _).eqTrans
        ((mapOne .pred assumeEq).eqTrans (subSucc _ _).symmEq))
  simpa only [l,r,size,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using h

def inside (h : Proof Δ (slot g i x)) :
    Proof Δ (Internal.lower (size g) (.unary .succ i)) := by
  have pos := (dropSize (Δ := Δ) g i).symmEq.eqTrans
    ((mapOne Lists.size (slotCell h)).eqTrans (sizeCons _ _))
  exact bigger (liveEq pos.symmEq (.succNotZero _))

def offset (u : Term n) (h : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (Internal.lower (plus u d) (.unary .succ (plus u i))) :=
  fitOfGap ((mapTwo .add (addSucc u i).symmEq (.refl (.binary .sub d (.unary .succ i)))).eqTrans
    ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl u) h)))

variable {s z N r past pivot : Term n}

def copiedRefl (a d u v j z : Term n) (key : Proof Δ (slot (dots s) y b)) :
    Proof Δ (same (result s a d u v j z) (plus (width u) y) (plus (width u) y)) :=
  resultRefl a d v j z (offset (width u) (inside key))

def shiftedCall (h : Reserve Δ N s y t i b c past pivot r)
    (room : Proof Δ (Internal.lower (credit a) (.unary .succ r)))
    (positive : Proof Δ (Internal.lower r .one))
    (d u v j z frame deps arg : Term n) :
    Proof Δ (.conj
      (.eq (runCall N (result s a d u v j z)
        (.binary sendCode (denial y t frame deps) (width u)) arg)
        (.unary .succ (result (result s a d u v j z) (copy b (width u) (cap a))
          (copy c (width u) (cap a)) past pivot i (plus (width u) t))))
      (.eq (snd (call (result s a d u v j z)
        (.binary sendCode (denial y t frame deps) (width u)) arg))
        (restored frame deps arg i))) :=
  h.afterTrip room positive (copiedRefl a d u v j z h.live.key) frame deps arg

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
