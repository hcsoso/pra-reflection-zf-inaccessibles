import TimeTravelZF.InstFailure

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan Rename

variable {a b x y h i d k r : Term n}
def negNext (a r k d : Term n) :
    Proof Δ (.eq (descent.child (Lift.request (negCode a) r k d)) (Lift.request a r k d)) := by
  have f := Lift.fields (Δ := Δ) (negCode a) r k d
  exact takeLt 2 _ (Lift.getTag 2 a r k d) (Lift.build (Lift.getBody 2 a r k d) f.rem f.data f.depth)

def existsNext (a r k d : Term n) :
    Proof Δ (.eq (descent.child (Lift.request (existsCode a) r k d))
      (Lift.request a (.unary .pred r) k (.unary .succ d))) := by
  have f := Lift.fields (Δ := Δ) (existsCode a) r k d
  have tag := Lift.getTag (Δ := Δ) 4 a r k d
  exact skipLt 3 1 _ tag (skipLt 4 0 _ tag (Lift.build (Lift.getBody 4 a r k d)
    (unaryComp .pred _ _ f.rem) f.data (unaryComp .succ _ _ f.depth)))

def joinNext (a b r k d : Term n) :
    Proof Δ (.eq (descent.child (Lift.request (sourceJoin a b) r k d))
      (.ternary .ifZero (checkedBody a r k d) (Lift.request a r k d) (Lift.request b r k d))) := by
  let xs := Lift.args (sourceJoin a b) r k d
  have f := Lift.fields (Δ := Δ) (sourceJoin a b) r k d
  have tag := Lift.getTag (Δ := Δ) 3 (.binary .pairCode a b) r k d
  have body := Lift.getBody (Δ := Δ) 3 (.binary .pairCode a b) r k d
  have l := (unaryComp .leftCode _ xs body).eqTrans (pairFields.left _ _)
  have u := (unaryComp .rightCode _ xs body).eqTrans (pairFields.right _ _)
  exact skipLt 3 0 _ tag (takeLt 3 _ tag (ternaryComp .ifZero _ _ _ xs (bodyEq f l)
    (Lift.build l f.rem f.data f.depth) (Lift.build u f.rem f.data f.depth)))

def negFall (bad : Failure Δ (negCode a) r k d) :
    Proof Δ (descent.Falls (Lift.request (negCode a) r k d)) := by
  have lt := bodySmaller (Δ := Δ) (.numeral 2) a
  have valid := liveEq (negScope (.unary .succ d) a) bad.valid
  have eq := (mapTwo scopedZF (.refl d)
    (Rename.atNeg instantiateIndex a r k bad.room.fits)).eqTrans (negScope _ _)
  exact fall (negNext _ _ _ _) lt
    ⟨bad.room.below lt,bad.slot,valid,eq.symmEq.eqTrans bad.lost⟩

def existsFall (bad : Failure Δ (existsCode a) r k d) :
    Proof Δ (descent.Falls (Lift.request (existsCode a) r k d)) := by
  have lt := bodySmaller (Δ := Δ) (.numeral 4) a
  have eq := (mapTwo scopedZF (.refl d)
    (Rename.atExists instantiateIndex a r k bad.room.fits)).symmEq.eqTrans bad.lost
  have shift := (mapTwo .add (bad.room.deeper lt) (.refl (.unary .rightCode k))).eqTrans
    (succAdd _ _)
  have slot := replaceBound (.refl _) (mapOne .succ shift.symmEq) (incBound bad.slot)
  refine fall (existsNext _ _ _ _) lt
    ⟨bad.room.bind lt,slot,existsScope bad.valid,?_⟩
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  exact .absurd (.impElim (formExists (d := d)
    (a := Rename.entry instantiateIndex a (.unary .pred r) k) (.logical (.premise .zero))) (PRA.under _ eq))

def joinFall (bad : Failure Δ (sourceJoin a b) r k d) :
    Proof Δ (descent.Falls (Lift.request (sourceJoin a b) r k d)) := by
  let P := Formula.eq (checkedBody a r k d) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  have parts := joinScope (d := .unary .succ d) (a := a) (b := b) bad.valid
  have nextEq := joinNext (Δ := Δ) a b r k d
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · have lt := leftSmaller (Δ := P :: Δ) (.numeral 3) a b
    have e := (PRA.under P nextEq).eqTrans
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
    exact fall e lt ⟨(bad.weaken _).room.below lt,PRA.under _ bad.slot,
      PRA.under _ (.conjLeft parts),assumeEq⟩
  · have lt := rightSmaller (Δ := P.neg :: Δ) (.numeral 3) a b
    have pos : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have e := (PRA.under P.neg nextEq).eqTrans
      ((mapThree .ifZero (.impElim (zeroCases _) pos) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    refine fall e lt ⟨(bad.weaken _).room.below lt,PRA.under _ bad.slot,
      PRA.under _ (.conjRight parts),?_⟩
    have eq := (mapTwo scopedZF (.refl d)
      (Rename.atJoin instantiateIndex a b r k bad.room.fits)).symmEq.eqTrans bad.lost
    refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
    exact .absurd (.impElim (formJoin (d := d)
      (a := Rename.entry instantiateIndex a r k) (b := Rename.entry instantiateIndex b r k)
      (PRA.under _ pos) (.logical (.premise .zero))) (PRA.under _ (PRA.under _ eq)))
end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
