import TimeTravelZF.PureRequest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Pure
open Script.Scan ZF.Bisimulation
open Rename (key depth)
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n} {s : Program 2}

def diff (s : Program 2) (a r k t w : Term n) :=
  delta (image (Rename.entry s a r k)) (Rename.entry s (image a) t w)

def diffP (s : Program 2) (a : Program 1) :=
  let f := Source.translate templates
  deltaP (f.apply₁ ((paramCourse (Renaming.step s)).apply₂ (pairCode.apply₂ a remS) envS))
    ((paramCourse (Renaming.step s)).apply₂ (pairCode.apply₂ (f.apply₁ a) remT) envT)

def diffEq (s : Program 2) {xs : Fin 1 → Term n} {p : Program 1}
    (h : Commute.Fields Δ xs a r k t w d) (e : Proof Δ (.eq (.app p xs) b)) :
    Proof Δ (.eq (.app (diffP s p) xs) (diff s b r k t w)) :=
  deltaEq (unaryComp (Source.translate templates) _ xs
    (binaryComp (paramCourse (Renaming.step s)) _ _ xs
      (binaryComp .pairCode _ _ xs e h.rs) h.es))
    (binaryComp (paramCourse (Renaming.step s)) _ _ xs
      (binaryComp .pairCode _ _ xs (unaryComp (Source.translate templates) _ xs e) h.rt) h.et)

def test (s : Program 2) : Program 1 :=
  let one := constNat 1 1
  ifZero.apply₃ guardP (ifZero.apply₃ (scopedZF.apply₂ Lift.depthP Lift.formulaP) one
    (ifZero.apply₃ (diffP s Lift.formulaP) one (.zero 1))) one

def next (s : Program 2) : Program 1 :=
  let tag := tailP.apply₁ Lift.formulaP
  let l := leftCode.apply₁ Lift.bodyP
  let u := rightCode.apply₁ Lift.bodyP
  let again := fun x => Lift.packP x Lift.remP Lift.envP Lift.depthP
  ifLt tag (constNat 1 3) (again Lift.bodyP)
    (ifLt tag (constNat 1 4) (ifZero.apply₃ (diffP s l) (again u) (again l))
      (Lift.packP Lift.bodyP (pairCode.apply₂ (pred.apply₁ remS) (pred.apply₁ remT))
        Lift.envP (succ.apply₁ Lift.depthP)))

def descent (s : Program 2) : Descent := ⟨test s,.leftCode,next s⟩

def value (s : Program 2) (a r k t w d : Term n) :=
  Term.ternary .ifZero (guard a r k t w)
    (.ternary .ifZero (.binary scopedZF d a) .one
      (.ternary .ifZero (diff s a r k t w) .one .zero)) .one

def openTest (s : Program 2) (a r k t w d : Term n) :
    Proof Δ (.eq (.unary (test s) (Commute.request a r k t w d)) (value s a r k t w d)) := by
  let xs := Commute.args a r k t w d
  have h := Commute.fields (Δ := Δ) a r k t w d
  have yes := oneEq (Δ := Δ) xs
  exact ternaryComp .ifZero _ _ _ xs (guardEq h)
    (ternaryComp .ifZero _ _ _ xs (binaryComp scopedZF _ _ xs h.depth h.formula) yes
      (ternaryComp .ifZero _ _ (.zero 1) xs (diffEq s h h.formula) yes (.equation (.zero xs)))) yes

structure Failure (Δ : List (Formula n)) (s : Program 2) (a r k t w d : Term n) where
  sync : Sync Δ a r k t w
  valid : Proof Δ (fitsAt d a)
  lost : Proof Δ (agrees s a r k t w).neg

def failure (h : Proof Δ ((descent s).good (Commute.request a r k t w d)).neg) :
    Failure Δ s a r k t w d := by
  let u := Term.ternary .ifZero (diff s a r k t w) .one .zero
  let v := Term.ternary .ifZero (.binary scopedZF d a) .one u
  have bad : Proof Δ (Formula.eq (value s a r k t w d) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((openTest s a r k t w d).eqTrans assumeEq))
  have z := Lift.forceLeft (x := guard a r k t w) (y := v) bad
  have first := (openTest s a r k t w d).eqTrans
    ((mapThree .ifZero z (.refl v) (.refl .one)).eqTrans (zeroBranch _ _))
  have valid : Proof Δ (fitsAt d a) := by
    refine .impIntro (.impElim (PRA.under _ h) ((PRA.under _ first).eqTrans ?_))
    exact (mapThree .ifZero assumeEq (.refl .one) (.refl u)).eqTrans (zeroBranch _ _)
  have last := first.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) valid)
    (.refl .one) (.refl u)).eqTrans (succBranch _ _ _))
  refine ⟨guardElim z,valid,.impIntro (.impElim (PRA.under _ h) ((PRA.under _ last).eqTrans ?_))⟩
  exact (mapThree .ifZero (deltaIntro assumeEq) (.refl .one) (.refl .zero)).eqTrans (zeroBranch _ _)

def success (u : Sync Δ a r k t w) (ok : Proof Δ (fitsAt d a))
    (h : Proof Δ ((descent s).good (Commute.request a r k t w d))) : Proof Δ (agrees s a r k t w) := by
  have first := (openTest s a r k t w d).eqTrans
    ((mapThree .ifZero (guardIntro u) (.refl _) (.refl .one)).eqTrans (zeroBranch _ _))
  have last := first.eqTrans ((mapThree .ifZero (Proof.impElim (zeroCases _) ok)
    (.refl .one) (.refl _)).eqTrans (succBranch _ _ _))
  exact deltaElim (.conjLeft (acceptZero (last.symmEq.eqTrans h)))

def weaken (h : Sync Δ a r k t w) (P : Formula n) : Sync (P :: Δ) a r k t w :=
  guardElim (PRA.under P (guardIntro h))

def fall {v u e : Term n}
    (nextEq : Proof Δ (.eq ((descent s).child (Commute.request a r k t w d)) (Commute.request b v k u w e)))
    (smaller : Proof Δ (Internal.lower a (.unary .succ b))) (bad : Failure Δ s b v k u w e) :
    Proof Δ ((descent s).Falls (Commute.request a r k t w d)) := by
  have size := (mapOne .leftCode nextEq).eqTrans (pairFields.left _ _)
  refine .conjIntro (.impIntro ?_) (replaceBound (pairFields.left _ _).symmEq
    (mapOne .succ size.symmEq) smaller)
  have ok : Proof ((descent s).good ((descent s).child (Commute.request a r k t w d)) :: Δ)
      ((descent s).good (Commute.request b v k u w e)) :=
    (mapOne (test s) (PRA.under _ nextEq.symmEq)).eqTrans assumeEq
  exact .absurd (.impElim (PRA.under _ bad.lost)
    (success (weaken bad.sync _) (PRA.under _ bad.valid) ok))
end TreeScan.Pure
end TimeTravelZF.Aux.Replay.Numeric.Internal
