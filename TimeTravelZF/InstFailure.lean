import TimeTravelZF.InstRequest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan Rename

variable {a b x y h i d k r : Term n}
structure Failure (Δ : List (Formula n)) (a r k d : Term n) where
  room : Room Δ a r k
  slot : Proof Δ (allowed d k r)
  valid : Proof Δ (fitsAt (.unary .succ d) a)
  lost : Proof Δ (.eq (checkedBody a r k d) .zero)


def Failure.weaken (h : Failure Δ a r k d) (P : Formula n) : Failure (P :: Δ) a r k d :=
  ⟨⟨PRA.under P h.room.fits,PRA.under P h.room.cap⟩,PRA.under P h.slot, PRA.under P h.valid, PRA.under P h.lost⟩

def Failure.move (h : Failure Δ a r k d) (e : Proof Δ (.eq a x)) : Failure Δ x r k d :=
  ⟨h.room.change e,h.slot,liveEq (mapTwo scopedZF (.refl (.unary .succ d)) e) h.valid,
    (mapTwo scopedZF (.refl _) (mapTwo (paramCourse (Renaming.step instantiateIndex))
      (mapTwo .pairCode e.symmEq (.refl r)) (.refl k))).eqTrans h.lost⟩

def failure (h : Proof Δ (descent.good (Lift.request a r k d)).neg) : Failure Δ a r k d := by
  let u := Term.ternary .ifZero (checkedBody a r k d) .zero .one
  let v := Term.ternary .ifZero (.binary scopedZF (.unary .succ d) a) .one u
  have bad : Proof Δ (Formula.eq (value a r k d) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((openTest a r k d).eqTrans assumeEq))
  have z := Lift.forceLeft (x := guardTerm a r k d) (y := v) bad
  have first := (openTest a r k d).eqTrans
    ((mapThree .ifZero z (.refl v) (.refl .one)).eqTrans (zeroBranch _ _))
  have valid : Proof Δ (fitsAt (.unary .succ d) a) := by
    refine .impIntro (.impElim (PRA.under _ h) ((PRA.under _ first).eqTrans ?_))
    exact (mapThree .ifZero assumeEq (.refl .one) (.refl u)).eqTrans (zeroBranch _ _)
  have last := first.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) valid)
    (.refl .one) (.refl u)).eqTrans (succBranch _ _ _))
  have u := Commute.splitZeros z
  have v' := Commute.splitZeros (Proof.conjRight u)
  exact ⟨⟨withinFromSub (.conjLeft u),withinFromSub (.conjLeft v')⟩,
    withinFromSub (.conjRight v'),valid,Lift.forceLeft (y := .zero)
    (.impIntro (.impElim (PRA.under _ h) ((PRA.under _ last).eqTrans assumeEq)))⟩

def success (room : Room Δ a r k) (slot : Proof Δ (allowed d k r)) (ok : Proof Δ (fitsAt (.unary .succ d) a))
    (h : Proof Δ (descent.good (Lift.request a r k d))) : Proof Δ (nonzeroTerm (checkedBody a r k d)) := by
  have z := Commute.addZeros (Commute.boundZero room.fits)
    (Commute.addZeros (Commute.boundZero room.cap) (Commute.boundZero slot))
  have first := (openTest a r k d).eqTrans ((mapThree .ifZero z (.refl _) (.refl .one)).eqTrans
    (zeroBranch _ _))
  have last := first.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) ok)
    (.refl .one) (.refl _)).eqTrans (succBranch _ _ _))
  exact needLive (liveEq (last.symmEq.eqTrans h).symmEq (.succNotZero .zero))

def fall {b t e : Term n} (nextEq : Proof Δ (.eq (descent.child (Lift.request a r k d)) (Lift.request b t k e)))
    (smaller : Proof Δ (Internal.lower a (.unary .succ b))) (bad : Failure Δ b t k e) :
    Proof Δ (descent.Falls (Lift.request a r k d)) := by
  have size := (mapOne .leftCode nextEq).eqTrans (pairFields.left _ _)
  refine .conjIntro (.impIntro ?_) (replaceBound (pairFields.left _ _).symmEq
    (mapOne .succ size.symmEq) smaller)
  have ok : Proof (descent.good (descent.child (Lift.request a r k d)) :: Δ)
      (descent.good (Lift.request b t k e)) :=
    (mapOne test (PRA.under _ nextEq.symmEq)).eqTrans assumeEq
  exact .absurd (.impElim (success (bad.weaken _).room (PRA.under _ bad.slot) (PRA.under _ bad.valid) ok)
    (PRA.under _ bad.lost))
end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
