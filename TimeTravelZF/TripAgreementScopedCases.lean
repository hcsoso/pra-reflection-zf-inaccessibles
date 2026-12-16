import TimeTravelZF.TripAgreementScopedTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
def recode (eq : Proof Δ (.eq a b)) (ok : Proof Δ (ObjectWalk.check b r b r u)) :
    Proof Δ (ObjectWalk.check a r a r u) := by
  have p := mapTwo .pairCode eq (.refl r)
  exact (mapTwo (paramCourse ObjectWalk.step) (mapTwo .pairCode p p) (.refl u)).eqTrans ok

def Frame.change (H : Frame Δ f r k E) (e : Proof Δ (.eq f g)) : Frame Δ g r k E :=
  ⟨H.rule,H.ev,(mapTwo (Inputs.check test) (mapTwo .pairCode e.symmEq (.refl _)) (.refl k)).eqTrans H.ih,
    replaceBound (.refl _) e H.fit,H.room.change (mapOne TriggerKeys.embedCode e),
    liveEq (mapTwo scopedZF (.refl _) e) H.scope⟩

def Frame.weaken (H : Frame Δ f r k E) (P : Formula n) : Frame (P :: Δ) f r k E :=
  ⟨H.rule,PRA.under P H.ev,PRA.under P H.ih,PRA.under P H.fit,
    ⟨PRA.under P H.room.fits,PRA.under P H.room.cap⟩,PRA.under P H.scope⟩

def atom (j : Nat) (lt : j < 2) (H : Frame Δ (joinCode j a b) r k E) :
    Proof Δ (resultAt (joinCode j a b) r k) := by
  have bound := Inst.strip (slotBound (d := limit k r) (x := atomWidth a b)
    (liveEq (scopeOpen _ _ _ (atomArity j lt a b)) H.scope))
  have m := maxBounds (Δ := Δ) a b
  exact recode (Rename.embedAtom j lt a b) (makePair j (by omega) r
    (H.rule.slot H.ev (extendBound bound (incBound (.conjLeft m))))
    (H.rule.slot H.ev (extendBound bound (incBound (.conjRight m)))))

def negative (H : Frame Δ (negCode a) r k E) : Proof Δ (resultAt (negCode a) r k) := by
  have l := bodySmaller (Δ := Δ) (.numeral 2) a
  have e := embedNeg (Δ := Δ) a
  have D := H.room.change e
  exact recode e (makeNeg D.fits D.fits (earlier H.ih (sameLevel H.fit l)
    (withinPrev (extendBound H.fit l)) (D.below (bodySmaller _ _))
    (liveEq (negScope _ _) H.scope)))

def joined (H : Frame Δ (sourceJoin a b) r k E) : Proof Δ (resultAt (sourceJoin a b) r k) := by
  have l := leftSmaller (Δ := Δ) (.numeral 3) a b
  have q := rightSmaller (Δ := Δ) (.numeral 3) a b
  have e := embedJoin (Δ := Δ) a b
  have D := H.room.change e
  have sc := joinScope H.scope
  exact recode e (makeBoth D.fits D.fits
    (earlier H.ih (sameLevel H.fit l) (withinPrev (extendBound H.fit l))
      (D.below (leftSmaller _ _ _)) (.conjLeft sc))
    (earlier H.ih (sameLevel H.fit q) (withinPrev (extendBound H.fit q))
      (D.below (rightSmaller _ _ _)) (.conjRight sc)))

def quantified (H : Frame Δ (existsCode a) r k E) : Proof Δ (resultAt (existsCode a) r k) := by
  have l := bodySmaller (Δ := Δ) (.numeral 4) a
  have e := embedExists (Δ := Δ) a
  have D := H.room.change e
  have m := bodySmaller (Δ := Δ) (.numeral 10) (embedded a)
  have dep := (mapTwo .add (D.deeper m) (.refl (fst k))).eqTrans (succAdd _ _)
  exact recode e (makeObject D.fits D.fits (earlier H.ih (TreeScan.underBinder H.fit l)
    (prevAllowance (extendBound H.fit l)) (D.bind m)
    (liveEq (mapTwo scopedZF dep.symmEq (.refl _)) (existsScope H.scope))))
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
