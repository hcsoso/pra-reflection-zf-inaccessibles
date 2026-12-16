import TimeTravelZF.LiftRequest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Lift
open Script.Scan Rename

structure Failure (Δ : List (Formula n)) (a r k d : Term n) where
  fit : Proof Δ (Internal.lower r a)
  valid : Proof Δ (fitsAt d a)
  lost : Proof Δ (.eq (result a r k d) .zero)

variable {a r k d x y : Term n}

def Failure.weaken (h : Failure Δ a r k d) (P : Formula n) : Failure (P :: Δ) a r k d :=
  ⟨PRA.under P h.fit, PRA.under P h.valid, PRA.under P h.lost⟩

def Failure.move (h : Failure Δ a r k d) (e : Proof Δ (.eq a x)) : Failure Δ x r k d :=
  ⟨replaceBound (.refl _) e h.fit,liveEq (mapTwo scopedZF (.refl d) e) h.valid,
    (mapTwo scopedZF (.refl _) (mapTwo (paramCourse (Renaming.step liftIndex))
      (mapTwo .pairCode e.symmEq (.refl r)) (.refl k))).eqTrans h.lost⟩

def forceLeft (h : Proof Δ (Formula.eq (.ternary .ifZero x y .one) .one).neg) :
    Proof Δ (.eq x .zero) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have pos : Proof (nonzeroTerm x :: Δ) (.eq x (.unary .succ (.unary .pred x))) :=
    .impElim (zeroCases _) (.logical (.premise .zero))
  exact .absurd (.impElim (PRA.under _ h)
    ((mapThree .ifZero pos (.refl y) (.refl .one)).eqTrans (succBranch _ _ _)))

def failure (h : Proof Δ (descent.good (request a r k d)).neg) : Failure Δ a r k d := by
  let u := Term.ternary .ifZero (result a r k d) .zero .one
  let v := Term.ternary .ifZero (.binary scopedZF d a) .one u
  have bad : Proof Δ (Formula.eq (value a r k d) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((openTest a r k d).eqTrans assumeEq))
  have z := forceLeft (x := .binary .sub a r) (y := v) bad
  have first := (openTest a r k d).eqTrans
    ((mapThree .ifZero z (.refl v) (.refl .one)).eqTrans (zeroBranch _ _))
  have valid : Proof Δ (fitsAt d a) := by
    refine .impIntro (.impElim (PRA.under _ h) ((PRA.under _ first).eqTrans ?_))
    exact (mapThree .ifZero assumeEq (.refl .one) (.refl u)).eqTrans (zeroBranch _ _)
  have last := first.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) valid)
    (.refl .one) (.refl u)).eqTrans (succBranch _ _ _))
  exact ⟨withinFromSub z,valid,forceLeft (y := .zero)
    (.impIntro (.impElim (PRA.under _ h) ((PRA.under _ last).eqTrans assumeEq)))⟩

def success (fit : Proof Δ (Internal.lower r a)) (ok : Proof Δ (fitsAt d a))
    (h : Proof Δ (descent.good (request a r k d))) : Proof Δ (nonzeroTerm (result a r k d)) := by
  have z := (mapTwo .sub (.refl a) fit.symmEq).eqTrans (subBound _ _)
  have first := (openTest a r k d).eqTrans ((mapThree .ifZero z (.refl _) (.refl .one)).eqTrans
    (zeroBranch _ _))
  have last := first.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) ok)
    (.refl .one) (.refl _)).eqTrans (succBranch _ _ _))
  exact needLive (liveEq (last.symmEq.eqTrans h).symmEq (.succNotZero .zero))

def fall {b t e : Term n} (nextEq : Proof Δ (.eq (descent.child (request a r k d)) (request b t k e)))
    (smaller : Proof Δ (Internal.lower a (.unary .succ b))) (bad : Failure Δ b t k e) :
    Proof Δ (descent.Falls (request a r k d)) := by
  have size := (mapOne .leftCode nextEq).eqTrans (pairFields.left _ _)
  refine .conjIntro (.impIntro ?_) (replaceBound (pairFields.left _ _).symmEq
    (mapOne .succ size.symmEq) smaller)
  have ok : Proof (descent.good (descent.child (request a r k d)) :: Δ)
      (descent.good (request b t k e)) :=
    (mapOne test (PRA.under _ nextEq.symmEq)).eqTrans assumeEq
  exact .absurd (.impElim (success (PRA.under _ bad.fit) (PRA.under _ bad.valid) ok)
    (PRA.under _ bad.lost))

end TreeScan.Lift
end TimeTravelZF.Aux.Replay.Numeric.Internal
