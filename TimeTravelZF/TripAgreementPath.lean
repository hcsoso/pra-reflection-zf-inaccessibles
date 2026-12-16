import TimeTravelZF.TripAgreementPaste

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

def freshEdge (s d j : Term n) (old : Proof Δ (slot (history v) i x))
    (live : Proof Δ (slot (history a) i w)) (u : Term n) :
    Proof Δ (mem (raw s a d u v j) (pair x (plus (width u) w))) :=
  catLeft _ (catRight _ (zipHit old (shiftHit _ live)))

def liveEdge (a d u v j : Term n) (hit : Proof Δ (same s w y)) :
    Proof Δ (mem (raw s a d u v j) (pair (plus (width u) w) (plus (width u) y))) :=
  catLeft _ (catLeft _ (catRight _ (shiftMem _ hit)))

def oldBound (s : Term n) (h : Proof Δ (Internal.lower (width u) (.unary .succ x))) :
    Proof Δ (Internal.lower (plus (width u) (count s)) (.unary .succ x)) :=
  extendBound (fitOfGap (.refl _)) h

def carrySame (a d u v j z : Term n)
    (l : Proof Δ (Internal.lower (count s) (.unary .succ w)))
    (r : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (same (result s a d u v j z) (plus (width u) w) (plus (width u) y)) :=
  changeMem (pasteEq _ _ _ _ _ _ _) (satSingle _ (offset _ l) (offset _ r)
    (direct (liveEdge _ _ _ _ _ hit)))

def keepSame (s a d v j z : Term n)
    (l : Proof Δ (Internal.lower (width u) (.unary .succ x)))
    (r : Proof Δ (Internal.lower (width u) (.unary .succ y)))
    (hit : Proof Δ (mem (equals u) (pair x y))) :
    Proof Δ (same (result s a d u v j z) x y) :=
  changeMem (pasteEq _ _ _ _ _ _ _) (satSingle _ (oldBound s l) (oldBound s r)
    (direct (catLeft _ (catLeft _ (catLeft _ hit)))))

/-- The two raw edges meet at the shifted live image of the original slot.
The middle vertex need not be either endpoint. -/
def resultSame (d j z : Term n)
    (old : Proof Δ (slot (history v) i x)) (live : Proof Δ (slot (history a) i w))
    (l : Proof Δ (Internal.lower (width u) (.unary .succ x)))
    (mid : Proof Δ (Internal.lower (count s) (.unary .succ w)))
    (r : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (same (result s a d u v j z) x (plus (width u) y)) :=
  changeMem (pasteEq _ _ _ _ _ _ _)
    (satPath _ (oldBound s l) (offset _ mid) (offset _ r)
      (direct (freshEdge s d j old live u)) (direct (liveEdge a d u v j hit)))

def resultReverse (d j z : Term n)
    (old : Proof Δ (slot (history v) i x)) (live : Proof Δ (slot (history a) i w))
    (l : Proof Δ (Internal.lower (width u) (.unary .succ x)))
    (mid : Proof Δ (Internal.lower (count s) (.unary .succ w)))
    (r : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (hit : Proof Δ (same s w y)) :
    Proof Δ (same (result s a d u v j z) (plus (width u) y) x) :=
  changeMem (pasteEq _ _ _ _ _ _ _)
    (satPath _ (offset _ r) (offset _ mid) (oldBound s l)
      (reverse (liveEdge a d u v j hit)) (reverse (freshEdge s d j old live u)))

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
