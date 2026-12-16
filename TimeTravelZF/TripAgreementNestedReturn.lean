import TimeTravelZF.TripAgreementNestedEdges

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk.Nested
open Occurrence Inputs

open Joint (probe mask)
open Triple (Rule sameDepth root combineScope applyWith)
def rule (f g s u a v h x m y w b k z : Term n) :
    Rule (world f s m y) (world g s w y)
      (world f probe (mask x) (mask y)) (world g probe (mask w) (mask y))
      (world f (result s a b u v k z) x (shift w (width u))) (rows s u a v h x m) where
  apply := by
    intro Γ r p i j l rows dep A B C D
    have e := sameDepth _ _ _ _ _ _ _ _ dep
    exact (Joint.context _ _ _ _ r).give (slot b k z rows
      ((Joint.context f s m y r).take A)
      (changeContext (.refl _) e.symmEq (.refl _) (.refl _) ((Joint.context g s w y p).take B))
      ((Joint.context f probe (mask x) (mask y) r).take C)
      (changeContext (.refl _) e.symmEq (.refl _) (.refl _)
        ((Joint.context g probe (mask w) (mask y) p).take D)))

def returnComparison (b k z : Term n) (rows : Proof Δ (Nested.rows s u a v h x m))
    (A : Proof Δ (ObjectWalk.compare f g s m y)) (C : Proof Δ (Joint.inScope f g x y))
    (arg : Proof Δ (Joint.valid l g s w y)) :
    Proof Δ (Joint.valid l f (result s a b u v k z) (shift w (width u)) x) := by
  refine Reverse.flipValid (.conjIntro ?_ (Pass.bindings (.refl _) (Joint.maskShift _ _)
    (combineScope C (.conjRight arg))))
  refine applyWith rows ?_ (root A (.conjLeft arg) C (.conjRight arg))
  simp only [riseRows,Joint.riseWorld,Joint.riseProbe,Joint.riseMask,
    Archive.Links.Cert.riseResult,Joint.riseOffset]
  exact rule _ _ _ _ _ _ _ _ _ _ _ _ _ _


def ready (s u a v h x m : Term n) :=
  Formula.conj (rows s u a v h x m) (.eq (mask m) (mask x))

def beginAt (old : Proof Δ (Mixed.ready s t h x m)) :
    Proof Δ (ready s (Annotation.page t) (Annotation.keyData t) (Annotation.pivot t) h x m) :=
  .conjIntro (fromSaved (.conjLeft old)) (.conjRight old)

def openAt (q : Term n) (old : Proof Δ (ready s u a v h x m)) :
    Proof Δ (ready s u a v (push .zero h) (push (plus (width u) q) x) (push q m)) :=
  .conjIntro (prepend q (.conjLeft old))
    ((Joint.maskPush _ _).eqTrans ((mapTwo .nodeCode (.refl _) (.conjRight old)).eqTrans
      (Joint.maskPush _ _).symmEq))

def atDenial (b k z : Term n) (old : Proof Δ (ready s u a v h x m))
    (receiver : Proof Δ (Joint.valid f g s m y)) (arg : Proof Δ (Joint.valid l g s w y)) :
    Proof Δ (Joint.valid l f (result s a b u v k z) (shift w (width u)) x) :=
  returnComparison b k z (.conjLeft old) (.conjLeft receiver)
    (Pass.bindings (Proof.conjRight old).symmEq (.refl _) (.conjRight receiver)) arg
end ObjectWalk.Nested

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
