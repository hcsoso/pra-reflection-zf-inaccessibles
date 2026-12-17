import TimeTravelZF.TripAgreementSlotBind

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace SlotMap
variable {op : Program 2}

/-- Moving past d further binders shifts both the old and new slot by d.
The induction formula is a single equation. -/
def offset (op : Program 2) (d k b j : Term n) :
    Proof Δ (.eq (renameAt op (plus d k) b (plus d j))
      (plus d (renameAt op k b j))) := by
  let l := renameAt op (plus (.var 0) (rise k)) (rise b) (plus (.var 0) (rise j))
  let r := plus (.var 0) (renameAt op (rise k) (rise b) (rise j))
  have h : Proof Δ ((Formula.eq l r).instantiate d) := by
    refine eqInd l r d ?_ ?_
    · simp only [l,r,renameAt,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapThree (underBinders op) (zeroAdd _) (zeroAdd _) (.refl _)).eqTrans
        (zeroAdd _).symmEq
    · simp only [l,r,renameAt,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapThree (underBinders op) (succAdd _ _) (succAdd _ _) (.refl _)).eqTrans
        ((Rename.underSucc op _ _ _).eqTrans ((mapOne .succ assumeEq).eqTrans (succAdd _ _).symmEq))
  simpa only [l,r,renameAt,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero] using h

def bound (op : Program 2) (b k : Term n) (lt : Proof Δ (upper j d)) :
    Proof Δ (.eq (renameAt op (plus d k) b j) j) :=
  Rename.fixedSlot op b (toUpper (extendBound (fitOfGap (.refl (plus d k)))
    (PairRange.strictBound lt)))

def freeIndex (op : Program 2) (b k : Term n) (hi : Proof Δ (Internal.lower j d)) :
    Proof Δ (.eq (renameAt op (plus d k) b j)
      (plus d (renameAt op k b (Occurrence.index j d)))) :=
  (mapThree (underBinders op) hi.symmEq (.refl _) (.refl _)).eqTrans (offset op d k b _)

def freeRead (ok : Proof Δ (reads op m k b x y)) (le : Proof Δ (Internal.lower m j))
    (hi : Proof Δ (Internal.lower j d)) :
    let t := renameAt op (plus d k) b j
    Proof Δ (.conj (Internal.lower t d)
      (.eq (Env.get x (Occurrence.index j d)) (Env.get y (Occurrence.index t d)))) := by
  have eq := freeIndex op b k hi
  have cut : Proof Δ (Internal.lower j (Occurrence.index j d)) :=
    fitOfGap ((addComm _ _).eqTrans hi)
  exact .conjIntro (fitOfGap eq.symmEq) ((lookup ok (extendBound le cut)).eqTrans
    (mapTwo getDefault (.refl _) ((mapTwo .sub eq (.refl d)).eqTrans (cancelFirst _ _)).symmEq))

end SlotMap
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
