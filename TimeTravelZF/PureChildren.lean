import TimeTravelZF.PureTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Pure
open Script.Scan ZF.Bisimulation
open Rename (key depth)
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n} {s : Program 2}

def negNext (s : Program 2) (a r k t w d : Term n) :
    Proof Δ (.eq ((descent s).child (Commute.request (negCode a) r k t w d)) (Commute.request a r k t w d)) := by
  have f := Commute.fields (Δ := Δ) (negCode a) r k t w d
  exact takeLt 2 _ (Lift.getTag 2 a _ _ d)
    (Lift.build (Lift.getBody 2 a _ _ d) f.rem f.data f.depth)

def existsNext (s : Program 2) (a r k t w d : Term n) :
    Proof Δ (.eq ((descent s).child (Commute.request (existsCode a) r k t w d))
      (Commute.request a (.unary .pred r) k (.unary .pred t) w (.unary .succ d))) := by
  have f := Commute.fields (Δ := Δ) (existsCode a) r k t w d
  have tag := Lift.getTag (Δ := Δ) 4 a (Rename.key r t) (Rename.key k w) d
  exact skipLt 3 1 _ tag (skipLt 4 0 _ tag (Lift.build (Lift.getBody 4 a _ _ d)
    (binaryComp .pairCode _ _ _ (unaryComp .pred _ _ f.rs) (unaryComp .pred _ _ f.rt))
    f.data (unaryComp .succ _ _ f.depth)))

def joinNext (s : Program 2) (a b r k t w d : Term n) :
    Proof Δ (.eq ((descent s).child (Commute.request (sourceJoin a b) r k t w d))
      (.ternary .ifZero (diff s a r k t w) (Commute.request b r k t w d) (Commute.request a r k t w d))) := by
  let xs := Commute.args (sourceJoin a b) r k t w d
  have f := Commute.fields (Δ := Δ) (sourceJoin a b) r k t w d
  have tag := Lift.getTag (Δ := Δ) 3 (.binary .pairCode a b) (Rename.key r t) (Rename.key k w) d
  have body := Lift.getBody (Δ := Δ) 3 (.binary .pairCode a b) (Rename.key r t) (Rename.key k w) d
  have l := (unaryComp .leftCode _ xs body).eqTrans (pairFields.left _ _)
  have u := (unaryComp .rightCode _ xs body).eqTrans (pairFields.right _ _)
  exact skipLt 3 0 _ tag (takeLt 3 _ tag (ternaryComp .ifZero _ _ _ xs (diffEq s f l)
    (Lift.build u f.rem f.data f.depth) (Lift.build l f.rem f.data f.depth)))

def negFall (bad : Failure Δ s (negCode a) r k t w d) :
    Proof Δ ((descent s).Falls (Commute.request (negCode a) r k t w d)) := by
  refine fall (negNext _ _ _ _ _ _ _) (bodySmaller _ _)
    ⟨bad.sync.negChild,liveEq (negScope d a) bad.valid,.impIntro ?_⟩
  exact .absurd (.impElim (PRA.under _ bad.lost)
    (Sync.neg (s := s) (weaken bad.sync _) (.logical (.premise .zero))))

def existsFall (bad : Failure Δ s (existsCode a) r k t w d) :
    Proof Δ ((descent s).Falls (Commute.request (existsCode a) r k t w d)) := by
  refine fall (existsNext _ _ _ _ _ _ _) (bodySmaller _ _)
    ⟨bad.sync.bindChild,existsScope bad.valid,.impIntro ?_⟩
  exact .absurd (.impElim (PRA.under _ bad.lost)
    (Sync.bind (s := s) (weaken bad.sync _) (.logical (.premise .zero))))

def joinFall (bad : Failure Δ s (sourceJoin a b) r k t w d) :
    Proof Δ ((descent s).Falls (Commute.request (sourceJoin a b) r k t w d)) := by
  let P := Formula.eq (diff s a r k t w) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  have parts := joinScope (d := d) (a := a) (b := b) bad.valid
  have nextEq := joinNext (Δ := Δ) s a b r k t w d
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · have e := (PRA.under P nextEq).eqTrans
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
    have left : Proof (P :: Δ) (agrees s a r k t w) := deltaElim assumeEq
    refine fall e (rightSmaller _ _ _)
      ⟨weaken bad.sync.rightChild _,PRA.under _ (.conjRight parts),.impIntro ?_⟩
    exact .absurd (.impElim (PRA.under _ (PRA.under P bad.lost))
      (Sync.join (s := s) (weaken (weaken bad.sync P) _) (PRA.under _ left)
        (.logical (.premise .zero))))
  · have pos : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have e := (PRA.under P.neg nextEq).eqTrans
      ((mapThree .ifZero (.impElim (zeroCases _) pos) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact fall e (leftSmaller _ _ _)
      ⟨weaken bad.sync.leftChild _,PRA.under _ (.conjLeft parts),
       .impIntro (.impElim (PRA.under _ pos) (deltaIntro assumeEq))⟩
end TreeScan.Pure
end TimeTravelZF.Aux.Replay.Numeric.Internal
