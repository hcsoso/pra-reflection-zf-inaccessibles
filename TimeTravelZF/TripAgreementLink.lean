import TimeTravelZF.TripAgreementMember

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def validAt (d x : Term n) := Internal.lower d (.unary .succ x)
def image (a i : Term n) := Env.get (history a) i

/-- i is a birth coordinate. The saved and live histories may store
different point numbers there. y is the caller's actual argument. -/
def linked (s u a v i x y : Term n) :=
  Formula.conj (slot (history v) i x)
    (.conj (slot (history a) i (image a i))
    (.conj (validAt (width u) x)
    (.conj (validAt (count s) (image a i))
    (.conj (validAt (count s) y) (same s (image a i) y)))))

def link (old : Proof Δ (slot (history v) i x)) (live : Proof Δ (slot (history a) i w))
    (l : Proof Δ (validAt (width u) x)) (m : Proof Δ (validAt (count s) w))
    (r : Proof Δ (validAt (count s) y)) (hit : Proof Δ (same s w y)) :
    Proof Δ (linked s u a v i x y) := by
  have e := Inputs.value live
  exact .conjIntro old (.conjIntro (live.eqTrans (mapOne .succ e.symmEq))
    (.conjIntro l (.conjIntro (replaceBound (.refl _) (mapOne .succ e.symmEq) m)
    (.conjIntro r ((mapTwo Lists.member (.refl _) (mapTwo .pairCode e (.refl _))).eqTrans hit)))))

def agrees (s x y : Term n) :=
  Formula.conj (validAt (count s) x) (.conj (validAt (count s) y)
    (.conj (same s x y) (same s y x)))

def deliver (d j z : Term n) (h : Proof Δ (linked s u a v i x y)) :
    Proof Δ (agrees (result s a d u v j z) x (plus (width u) y)) := by
  have A := Proof.conjRight h
  have B := Proof.conjRight A
  have C := Proof.conjRight B
  have D := Proof.conjRight C
  have e := (countTrip (Δ := Δ) s a d u v j z).symmEq
  exact .conjIntro (replaceBound e (.refl _) (oldBound s (.conjLeft B)))
    (.conjIntro (replaceBound e (.refl _) (offset _ (.conjLeft D)))
      (.conjIntro (resultSame d j z (.conjLeft h) (.conjLeft A) (.conjLeft B)
        (.conjLeft C) (.conjLeft D) (.conjRight D))
        (resultReverse d j z (.conjLeft h) (.conjLeft A) (.conjLeft B)
          (.conjLeft C) (.conjLeft D) (.conjRight D))))

def copiedSlot (m b : Term n) (h : Proof Δ (slot (history a) i w)) :
    Proof Δ (slot (history (copy a m b)) i (plus m w)) :=
  (mapTwo Lists.lookup (carried a m b).hist (.refl _)).eqTrans (shiftHit _ h)

def carry (b c t p j z : Term n) (h : Proof Δ (linked s u a v i x y)) :
    Proof Δ (linked (result s b c t p j z) u (copy a (width t) (cap b)) v i x (plus (width t) y)) := by
  have A := Proof.conjRight h
  have B := Proof.conjRight A
  have C := Proof.conjRight B
  have D := Proof.conjRight C
  have e := (countTrip (Δ := Δ) s b c t p j z).symmEq
  exact link (.conjLeft h) (copiedSlot _ _ (.conjLeft A)) (.conjLeft B)
    (replaceBound e (.refl _) (offset _ (.conjLeft C)))
    (replaceBound e (.refl _) (offset _ (.conjLeft D)))
    (carrySame _ _ _ _ _ _ (.conjLeft C) (.conjLeft D) (.conjRight D))

def carriedReturn (b c t p j z d k r : Term n) (h : Proof Δ (linked s u a v i x y)) :
    let next := result s b c t p j z
    let key := copy a (width t) (cap b)
    let mark := copy d (width t) (cap b)
    Proof Δ (agrees (result next key mark u v k (plus (width t) r)) x
      (plus (width u) (plus (width t) y))) :=
  deliver _ _ _ (carry b c t p j z h)

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
