import TimeTravelZF.TripAgreementJointRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
open Inputs.Archive.Links.Cert (riseOutput riseResult)

def preserve (E : Extension (rise s) (rise t)) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f g t x y) := by
  refine prove (u := world f s x y) (v := world f s x y) (w := world f t x y) ?_ old old
  rw [riseWorld,riseWorld]
  exact E.rule _ _ _

def draw (N a k : Term n) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f g (output N s a k) x y) := by
  refine preserve ?_ old
  rw [riseOutput]
  exact ⟨fun h => drawEdge _ _ _ h⟩

def freeze (t a d v j z : Term n) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f g (result t a d (snd s) v j z) x y) := by
  refine preserve ?_ old
  rw [riseResult]
  have e : rise (snd s) = snd (rise s) := by simp only [snd,rise,Term.rename_unary]
  rw [e]
  exact ⟨fun h => frozenEdge _ _ _ _ _ _ h⟩

def carry (a d u v j z : Term n) (old : Proof Δ (ObjectWalk.compare f g s x y))
    (guard : Proof Δ (inScope f g x y)) :
    Proof Δ (ObjectWalk.compare f g (result s a d u v j z) (shift x (width u)) (shift y (width u))) := by
  refine prove (u := world f s x y) (v := world f probe (mask x) (mask y))
    (w := world f (result s a d u v j z) (shift x (width u)) (shift y (width u))) ?_ old guard
  rw [riseWorld,riseWorld,riseWorld,riseProbe,riseMask,riseMask,riseResult,riseOffset,riseOffset]
  exact shiftRule _ _ _ _ _ _ _ _ _ _

def valid (f g s x y : Term n) := Formula.conj (ObjectWalk.compare f g s x y) (inScope f g x y)

def copy (a d u v j z : Term n) (old : Proof Δ (valid f g s x y)) :
    Proof Δ (valid f g (result s a d u v j z) (shift x (width u)) (shift y (width u))) :=
  .conjIntro (carry a d u v j z (.conjLeft old) (.conjRight old)) (shiftScope _ (.conjRight old))

def enter (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s x y)) (wit : Proof Δ (agrees s a b)) :
    Proof Δ (valid f g s (push a x) (push b y)) :=
  .conjIntro (Pass.underObject (.conjLeft old) wit) (openScope _ _ (.conjRight old))
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
