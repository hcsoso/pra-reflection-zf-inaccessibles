import TimeTravelZF.TripAgreementSeal

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows

/-- Copying moves the current member and its image in the mark history.
The lower edge belongs to the frozen page and needs no transport. -/
def openCopied (b c t f k m z : Term n) (tail : Proof Δ (pending s u a v g p q))
    (l : Proof Δ (validAt (width u) x)) (mid : Proof Δ (validAt (count s) w))
    (r : Proof Δ (validAt (count s) y))
    (live : Proof Δ (slot (history d) x w)) (down : Proof Δ (mem (pastDown u) (pair x j)))
    (hit : Proof Δ (same s w y)) :
    let next := result s b c t f k m
    let key := copy a (width t) (cap b)
    let mark := copy d (width t) (cap b)
    Proof Δ (done (result next key mark u v j (plus (width t) z))
      (push x g) (push x p) (shift (shift (push y q) (width t)) (width u))) := by
  have e := (countTrip (Δ := Δ) s b c t f k m).symmEq
  have ok := openSeal (plus (width t) z) (carry b c t f k m tail) l
    (replaceBound e (.refl _) (offset _ mid)) (replaceBound e (.refl _) (offset _ r))
    (copiedSlot (width t) (cap b) live) down (carrySame b c t f k m mid r hit)
  exact changeCaller (mapTwo shiftSlots (shiftCons y q (width t)).symmEq (.refl _)) ok
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
