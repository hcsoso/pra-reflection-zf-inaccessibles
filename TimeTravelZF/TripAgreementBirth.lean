import TimeTravelZF.TripAgreementDraw

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def bornLink (N : Term n) (early : Proof Δ (validAt (count s) i)) :
    Proof Δ (linked (two N s) (snd (roof N s)) (fresh N s) (fresh N s) i i i) := by
  have raw := Inputs.available early
  have old := Birth.oldSlot N .zero raw
  have now := Birth.oldSlot N .zero old
  have pos := (mapTwo Lists.lookup (freshHist (Δ := Δ) N s) (.refl _)).eqTrans (rangeSlot early)
  exact link pos pos (inside old) (inside now) (inside now) (liveRefl now)

def moveLink (eq : Proof Δ (.eq t s)) (h : Proof Δ (linked s u a v i x y)) :
    Proof Δ (linked t u a v i x y) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft (.conjRight (.conjRight h)))
      (moveSame eq (.conjRight (.conjRight (.conjRight h))))))

def issued (N s x : Term n) (early : Proof Δ (validAt (count (prior N s x .zero)) i)) :
    let q := prior N s x .zero
    Proof Δ (linked (post N s x .zero) (snd (roof N q)) (fresh N q) (fresh N q) i i i) :=
  moveLink (Birth.finish N (mid N s x (.numeral 2)) .zero) (bornLink N early)

def atDraw (N x : Term n) (early : Proof Δ (validAt (count s) i)) :
    let q := prior N s x .zero
    Proof Δ (linked (post N s x .zero) (snd (roof N q)) (fresh N q) (fresh N q) i i i) := by
  have eq := Inputs.Archive.Links.Cert.Vault.Special.widthAt (Δ := Δ) N s x
  exact issued N s x (extendBound (fitOfGap eq.symmEq) early)

def viaMark (h : Marker Δ y j a d) (early : Proof Δ (validAt j i))
    (look : Proof Δ (slot (history d) i w)) : Proof Δ (slot (history a) i w) := by
  have valid := replaceBound h.length.symmEq (.refl _) early
  have prior := Inputs.available valid
  have next := (mapTwo Lists.lookup h.last (.refl _)).eqTrans (Birth.keep _ prior)
  exact prior.eqTrans (next.symmEq.eqTrans look)

def resume (z : Term n) (h : Marker Δ t j a d)
    (origin : Proof Δ (.eq (history v) (indices j)))
    (pivot : Proof Δ (slot (fst u) j v)) (early : Proof Δ (validAt j i))
    (look : Proof Δ (slot (history d) i w))
    (mw : Proof Δ (validAt (count s) w)) (my : Proof Δ (validAt (count s) y))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (agrees (result s a d u v j z) i (plus (width u) y)) :=
  deliver _ _ _ (link ((mapTwo Lists.lookup origin (.refl _)).eqTrans (rangeSlot early))
    (viaMark h early look) (extendBound (withinPrev (inside pivot)) early) mw my hit)

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
