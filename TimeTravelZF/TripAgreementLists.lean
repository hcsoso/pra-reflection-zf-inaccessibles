import TimeTravelZF.TripAgreementRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows
open Inputs

def read (h : Proof Δ (pending s u a v g x y)) (lt : Proof Δ (inRange g i)) :
    Proof Δ (linked s u a v (Env.get g i) (Env.get x i) (Env.get y i)) :=
  decode (atRow h lt)

def recovered (h : Proof Δ (done s g x y)) (lt : Proof Δ (inRange g i)) :
    Proof Δ (agrees s (Env.get x i) (Env.get y i)) :=
  decode (atRow h lt)

def shifted (m : Term n) (len : Proof Δ (.eq (size y) (size g))) (lt : Proof Δ (inRange g i)) :
    Proof Δ (.eq (plus m (Env.get y i)) (Env.get (shift y m) i)) :=
  (Inputs.value (shiftHit m (available (replaceBound len.symmEq (.refl _) lt)))).symmEq

def movedSize (m : Term n) (len : Proof Δ (.eq (size y) (size g))) :
    Proof Δ (.eq (size (shift y m)) (size g)) :=
  (Proof.conjLeft (shiftedHistory y .zero m)).eqTrans len

def draw (N t k : Term n) (h : Proof Δ (pending s u a v g x y)) :
    Proof Δ (pending (output N s t k) u a v g x y) := by
  refine Inputs.build (.conjLeft h) (.conjLeft (.conjRight h)) (.impIntro ?_)
  exact encode (Agreement.draw N t k (read (PRA.under _ h) assumeEq))

def carry (b c t p j z : Term n) (h : Proof Δ (pending s u a v g x y)) :
    Proof Δ (pending (result s b c t p j z) u (copy a (width t) (cap b)) v g x (shift y (width t))) := by
  have len := Proof.conjLeft (Proof.conjRight h)
  refine Inputs.build (.conjLeft h) (movedSize _ len) (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _) (shifted _ (PRA.under _ len) assumeEq)
    (encode (Agreement.carry b c t p j z (read (PRA.under _ h) assumeEq)))

def deliver (d j z : Term n) (h : Proof Δ (pending s u a v g x y)) :
    Proof Δ (done (result s a d u v j z) g x (shift y (width u))) := by
  have len := Proof.conjLeft (Proof.conjRight h)
  refine Inputs.build (.conjLeft h) (movedSize _ len) (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _) (shifted _ (PRA.under _ len) assumeEq)
    (encode (Agreement.deliver d j z (read (PRA.under _ h) assumeEq)))

def save (N t : Term n) (early : Proof Δ (Env.live (count s) g)) :
    let q := prior N s t .zero
    Proof Δ (pending (post N s t .zero) (snd (roof N q)) (fresh N q) (fresh N q) g g g) := by
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  exact encode (atDraw N t (Env.everyIndex (PRA.under _ early) _))

def copiedReturn (b c t p j z d k r : Term n) (h : Proof Δ (pending s u a v g x y)) :
    let next := result s b c t p j z
    let key := copy a (width t) (cap b)
    let mark := copy d (width t) (cap b)
    Proof Δ (done (result next key mark u v k (plus (width t) r)) g x
      (shift (shift y (width t)) (width u))) :=
  deliver _ _ _ (carry b c t p j z h)
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
