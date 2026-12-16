import TimeTravelZF.LiftFailure

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Lift
open Script.Scan

variable {s : Shift}

variable {a b r k d : Term n}

def getTag (j : Nat) (a r k d : Term n) :
    Proof Δ (.eq (.app (tailP.apply₁ formulaP) (args (tagTerm j a) r k d)) (.numeral j)) :=
  (unaryComp tailP _ _ (fields _ _ _ _).formula).eqTrans (pairFields.tailNode _ _)

def getBody (j : Nat) (a r k d : Term n) :
    Proof Δ (.eq (.app bodyP (args (tagTerm j a) r k d)) a) :=
  (unaryComp headP _ _ (fields _ _ _ _).formula).eqTrans (pairFields.headNode _ _)

def negNext (s : Shift) (a r k d : Term n) :
    Proof Δ (.eq ((descent s).child (request (negCode a) r k d)) (request a r k d)) := by
  have f := fields (Δ := Δ) (negCode a) r k d
  exact takeLt 2 _ (getTag 2 a r k d) (build (getBody 2 a r k d) f.rem f.data f.depth)

def existsNext (s : Shift) (a r k d : Term n) :
    Proof Δ (.eq ((descent s).child (request (existsCode a) r k d))
      (request a (.unary .pred r) k (.unary .succ d))) := by
  have f := fields (Δ := Δ) (existsCode a) r k d
  have tag := getTag (Δ := Δ) 4 a r k d
  exact skipLt 3 1 _ tag (skipLt 4 0 _ tag (build (getBody 4 a r k d)
    (unaryComp .pred _ _ f.rem) f.data (unaryComp .succ _ _ f.depth)))

def joinNext (s : Shift) (a b r k d : Term n) :
    Proof Δ (.eq ((descent s).child (request (sourceJoin a b) r k d))
      (.ternary .ifZero (result s a r k d) (request a r k d) (request b r k d))) := by
  let xs := args (sourceJoin a b) r k d
  have f := fields (Δ := Δ) (sourceJoin a b) r k d
  have tag := getTag (Δ := Δ) 3 (.binary .pairCode a b) r k d
  have body := getBody (Δ := Δ) 3 (.binary .pairCode a b) r k d
  have l := (unaryComp .leftCode _ xs body).eqTrans (pairFields.left _ _)
  have u := (unaryComp .rightCode _ xs body).eqTrans (pairFields.right _ _)
  exact skipLt 3 0 _ tag (takeLt 3 _ tag (ternaryComp .ifZero _ _ _ xs (resultEq s f l)
    (build l f.rem f.data f.depth) (build u f.rem f.data f.depth)))

def negFall (bad : Failure s Δ (negCode a) r k d) :
    Proof Δ ((descent s).Falls (request (negCode a) r k d)) := by
  have lt := bodySmaller (Δ := Δ) (.numeral 2) a
  have valid := liveEq (negScope d a) bad.valid
  have eq := (mapTwo scopedZF (.refl (.unary s.width d))
    (Rename.atNeg s.indexMap a r k bad.fit)).eqTrans (negScope _ _)
  exact fall (negNext s _ _ _ _) lt
    ⟨extendBound bad.fit (withinPrev lt),valid,eq.symmEq.eqTrans bad.lost⟩

def existsFall (bad : Failure s Δ (existsCode a) r k d) :
    Proof Δ ((descent s).Falls (request (existsCode a) r k d)) := by
  have lt := bodySmaller (Δ := Δ) (.numeral 4) a
  have eq := (mapTwo scopedZF (.refl (.unary s.width d))
    (Rename.atExists s.indexMap a r k bad.fit)).symmEq.eqTrans bad.lost
  refine fall (existsNext s _ _ _ _) lt
    ⟨prevAllowance (extendBound bad.fit lt),existsScope bad.valid,?_⟩
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  exact .absurd (.impElim (formExists (d := .unary s.width d)
    (a := Rename.entry s.indexMap a (.unary .pred r) k)
    (liveEq (mapTwo scopedZF (s.succWidth d) (.refl _)) (.logical (.premise .zero)))) (PRA.under _ eq))

def joinFall (bad : Failure s Δ (sourceJoin a b) r k d) :
    Proof Δ ((descent s).Falls (request (sourceJoin a b) r k d)) := by
  let P := Formula.eq (result s a r k d) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  have parts := joinScope (d := d) (a := a) (b := b) bad.valid
  have nextEq := joinNext s (Δ := Δ) a b r k d
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · have lt := leftSmaller (Δ := P :: Δ) (.numeral 3) a b
    have e := (PRA.under P nextEq).eqTrans
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
    exact fall e lt ⟨extendBound (PRA.under _ bad.fit) (withinPrev lt),
      PRA.under _ (.conjLeft parts),assumeEq⟩
  · have lt := rightSmaller (Δ := P.neg :: Δ) (.numeral 3) a b
    have pos : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have e := (PRA.under P.neg nextEq).eqTrans
      ((mapThree .ifZero (.impElim (zeroCases _) pos) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    refine fall e lt ⟨extendBound (PRA.under _ bad.fit) (withinPrev lt),
      PRA.under _ (.conjRight parts),?_⟩
    have eq := (mapTwo scopedZF (.refl (.unary s.width d))
      (Rename.atJoin s.indexMap a b r k bad.fit)).symmEq.eqTrans bad.lost
    refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
    exact .absurd (.impElim (formJoin (d := .unary s.width d)
      (a := Rename.entry s.indexMap a r k) (b := Rename.entry s.indexMap b r k)
      (PRA.under _ pos) (.logical (.premise .zero))) (PRA.under _ (PRA.under _ eq)))

end TreeScan.Lift
end TimeTravelZF.Aux.Replay.Numeric.Internal
