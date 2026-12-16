import TimeTravelZF.TripAgreementJointReplay

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Mixed
open Joint
/-- The live image list is indexed by the saved frame, independently
of the variable numbering used by the caller. -/
def exactRows (s u a v h x m : Term n) :=
  Formula.conj (Rows.pending s u a v h x m) (Rows.selects h (history a) m)

def save (N t : Term n) (early : Proof Δ (Env.live (count s) h)) :
    let q := prior N s t .zero
    Proof Δ (exactRows (post N s t .zero) (snd (roof N q)) (fresh N q) (fresh N q) h h h) := by
  let q := prior N s t .zero
  have len := Archive.Links.Cert.Vault.Special.widthAt (Δ := Δ) N s t
  refine .conjIntro (Rows.save N t early) (Inputs.build (.refl _) (.refl _) (.impIntro ?_))
  let i := witness (Inputs.inspect Rows.lookupTest) (size h) (bundle (history (fresh N q)) h h h)
  have bound := extendBound (fitOfGap (PRA.under (inRange h i) len.symmEq))
    (Env.everyIndex (PRA.under _ early) i)
  exact Rows.lookupRow ((mapTwo Lists.lookup (freshHist N q) (.refl _)).eqTrans (rangeSlot bound))

def draw (N t k : Term n) (old : Proof Δ (exactRows s u a v h x m)) :
    Proof Δ (exactRows (output N s t k) u a v h x m) :=
  .conjIntro (Rows.draw N t k (.conjLeft old)) (.conjRight old)

def move (b c t p j z : Term n) (old : Proof Δ (exactRows s u a v h x m)) :
    Proof Δ (exactRows (result s b c t p j z) u (copy a (width t) (cap b)) v h x (shift m (width t))) := by
  have sel := Rows.shiftSelection (width t) (Proof.conjRight old)
  have eq := (carried (Δ := Δ) a (width t) (cap b)).hist
  exact .conjIntro (Rows.carry b c t p j z (.conjLeft old))
    (.conjIntro (.conjLeft sel) (.conjIntro (.conjLeft (.conjRight sel))
      ((mapTwo (Inputs.check (Inputs.inspect Rows.lookupTest)) (.refl _)
        (mapTwo .pairCode eq (.refl _))).eqTrans (.conjRight (.conjRight sel)))))

def meet (ok : Proof Δ (exactRows s u a v h x m)) (lt : Proof Δ (inRange x i))
    (hit : Proof Δ (agrees s (Env.get m i) y)) :
    Proof Δ (linked s u a v (Env.get h i) (Env.get x i) y) := by
  have pending := Proof.conjLeft ok
  have here := replaceBound (Proof.conjLeft pending) (.refl _) lt
  have entry := Rows.read pending here
  have live := Rows.selected (Proof.conjRight ok) here
  exact link (.conjLeft entry) live (.conjLeft (.conjRight (.conjRight entry)))
    (.conjLeft hit) (.conjLeft (.conjRight hit)) (.conjLeft (.conjRight (.conjRight hit)))
end Mixed
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
