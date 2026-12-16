import TimeTravelZF.TripAgreementTripleInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Triple
variable {E : Formula n}

open Joint (probe mask)
def sameDepth (f h s m w y r p : Term n)
    (e : Proof Δ (.eq (Rename.depth (world f s m y) r) (Rename.depth (world h s w y) p))) :
    Proof Δ (.eq (.binary .sub f r) (.binary .sub h p)) :=
  (Joint.context f s m y r).level.symmEq.eqTrans (e.eqTrans (Joint.context h s w y p).level)

def rule (f g s u a v h x m y w b k z : Term n) :
    Rule (world f s m y) (world g s w y)
      (world f probe (mask x) (mask y)) (world g probe (mask w) (mask y))
      (world f (result s a b u v k z) x (shift w (width u))) (Mixed.exactRows s u a v h x m) where
  apply := by
    intro Γ r p i j l rows dep A B C D
    have e := sameDepth _ _ _ _ _ _ _ _ dep
    exact (Joint.context _ _ _ _ r).give (slot b k z rows
      ((Joint.context f s m y r).take A)
      (changeContext (.refl _) e.symmEq (.refl _) (.refl _) ((Joint.context g s w y p).take B))
      ((Joint.context f probe (mask x) (mask y) r).take C)
      (changeContext (.refl _) e.symmEq (.refl _) (.refl _)
        ((Joint.context g probe (mask w) (mask y) p).take D)))

def maskRule (f g x w y : Term n) :
    Rule (world f probe (mask x) (mask y)) (world g probe (mask w) (mask y))
      (world f probe (mask x) (mask y)) (world g probe (mask w) (mask y))
      (world f probe (mask x) (mask w)) (.eq .zero .zero) where
  apply := by
    intro Γ r p i j l _ dep A B _ _
    have e := sameDepth _ _ _ _ _ _ _ _ dep
    exact (Joint.context _ _ _ _ r).give (scopeSlot
      ((Joint.context f probe (mask x) (mask y) r).take A)
      (changeContext (.refl _) e.symmEq (.refl _) (.refl _)
        ((Joint.context g probe (mask w) (mask y) p).take B)))

def root (A : Proof Δ (ObjectWalk.compare f g s x y)) (B : Proof Δ (ObjectWalk.compare h g s w y))
    (C : Proof Δ (ObjectWalk.compare f g t i j)) (D : Proof Δ (ObjectWalk.compare h g t l j)) :
    Proof Δ (premise f f g g h h (world f s x y) (world h s w y)
      (world f t i j) (world h t l j)) :=
  assemble (Rename.initial f (pair s (pair x y))) (withinSelf _)
    (Rename.initial h (pair s (pair w y))) ((start s f x y).level.eqTrans (start s h w y).level.symmEq)
    A B C D

def combineScope (A : Proof Δ (Joint.inScope f g x y)) (B : Proof Δ (Joint.inScope h g w y)) :
    Proof Δ (Joint.inScope f h x w) := by
  refine applyWith (E := .eq .zero .zero) (.refl _) ?_ (root A B A B)
  simp only [Joint.riseWorld,Joint.riseProbe,Joint.riseMask,Formula.weaken,Formula.rename,Term.rename_zero]
  exact maskRule _ _ _ _ _

def returnComparison (b k z : Term n) (rows : Proof Δ (Mixed.exactRows s u a v h x m))
    (A : Proof Δ (ObjectWalk.compare f g s m y)) (C : Proof Δ (Joint.inScope f g x y))
    (arg : Proof Δ (Joint.valid l g s w y)) :
    Proof Δ (Joint.valid l f (result s a b u v k z) (shift w (width u)) x) := by
  refine Reverse.flipValid (.conjIntro ?_ (Pass.bindings (.refl _) (Joint.maskShift _ _)
    (combineScope C (.conjRight arg))))
  refine applyWith rows ?_ (root A (.conjLeft arg) C (.conjRight arg))
  simp only [Mixed.riseRows,Joint.riseWorld,Joint.riseProbe,Joint.riseMask,
    Archive.Links.Cert.riseResult,Joint.riseOffset]
  exact rule _ _ _ _ _ _ _ _ _ _ _ _ _ _

def atReturn (rows : Proof Δ (Mixed.ready s t h x m))
    (receiver : Proof Δ (Joint.valid f g s m y)) (arg : Proof Δ (Joint.valid l g s w y)) :
    Proof Δ (Joint.valid l f (Archive.Links.Cert.Vault.Special.Mixed.boardFor s t)
      (shift w (width (Annotation.page t))) x) :=
  returnComparison _ _ _ (.conjLeft rows) (.conjLeft receiver)
    (Pass.bindings (Proof.conjRight rows).symmEq (.refl _) (.conjRight receiver)) arg
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
