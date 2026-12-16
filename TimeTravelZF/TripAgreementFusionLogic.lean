import TimeTravelZF.TripAgreementFusionAtoms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Form
open Inputs.Archive.Links.Cert.Vault
variable {mode : Bool}

def unary (mode : Bool) (j : Nat) (ok : j = 8 ∨ j = 10) (a d v : Term n) :
    Proof Δ (.eq (run mode (tagTerm j a) d v) (tagTerm j (run mode a d v))) := by
  by_cases eq : j = 8
  · subst j
    exact (Walk.at8 mode _ _ _ (room _ _ _)).eqTrans
      (mapTwo .nodeCode (.refl _) (sub mode _ _ (bodySmaller _ _)))
  · have eq10 := ok.resolve_left eq
    subst j
    exact (Walk.at10 mode _ _ _ (room _ _ _)).eqTrans
      (mapTwo .nodeCode (.refl _) (sub mode _ _ (bodySmaller _ _)))

def oneChild (j : Nat) (ok : j = 8 ∨ j = 10) (h : Proof Δ (goal a d w x)) :
    Proof Δ (goal (tagTerm j a) d w x) :=
  (congr false (unary true j ok a _ w) (.refl _) (.refl _)).eqTrans
    ((unary false j ok _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) h).eqTrans (unary true j ok a _ _).symmEq))

def conjunction (mode : Bool) (a b d v : Term n) :
    Proof Δ (.eq (run mode (joinCode 9 a b) d v)
      (joinCode 9 (run mode a d v) (run mode b d v))) :=
  (Walk.at9 mode _ _ _ _ (room _ _ _)).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (sub mode _ _ (leftSmaller _ _ _)) (sub mode _ _ (rightSmaller _ _ _))))

def both (L : Proof Δ (goal a d w x)) (B : Proof Δ (goal b d w x)) :
    Proof Δ (goal (joinCode 9 a b) d w x) :=
  (congr false (conjunction true a b _ w) (.refl _) (.refl _)).eqTrans
    ((conjunction false _ _ _ _).eqTrans
      ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode L B)).eqTrans (conjunction true a b _ _).symmEq))

def skip {A B : Program 3} (j : Nat) (le : j ≤ 11)
    (tag : Proof Δ (.eq (.app P ys) k)) (hi : Proof Δ (Internal.lower k (.numeral 11)))
    (out : Proof Δ (.eq (.app B ys) x)) :
    Proof Δ (.eq (.app (ifLt P (constNat 3 j) A B) ys) x) :=
  takeZero _ _ _ ys ((binaryComp .sub _ _ ys (numeralEquation ys j) tag).eqTrans
    (Commute.boundZero (extendBound hi (Raise.numeralLe j 11 le)))) out

/-- The evaluator treats every head at least eleven as a binder. -/
def binder (mode : Bool) (a d v : Term n) (hi : Proof Δ (Internal.lower k (.numeral 11))) :
    Proof Δ (.eq (run mode (.binary .nodeCode k a) d v)
      (.binary .nodeCode k (run mode a (.unary .succ d) v))) := by
  let f := Term.binary .nodeCode k a
  let u := frame f d v
  let ts := Walk.inputs mode f f u
  have raw := Walk.original (Δ := Δ) mode f f u
  have tag := (firstEq raw).eqTrans (headEq _ _)
  have read := Walk.read ((moreEq raw).eqTrans (tailEq _ _))
    (unaryComp .pred _ ts (Walk.rem mode _ _ _)) (TreeScan.underBinder (withinSelf _) (bodySmaller _ _))
  have out := read.eqTrans (bind mode d v (bodySmaller _ _))
  refine (courseEquation (Walk.step mode) (Rename.key f f) u).eqTrans ?_
  unfold Walk.step
  exact binaryComp .nodeCode _ _ ts tag
    (skip 5 (by decide) tag hi (skip 6 (by decide) tag hi (skip 8 (by decide) tag hi
      (skip 9 (by decide) tag hi (skip 10 (by decide) tag hi (skip 11 (by decide) tag hi out))))))

def descend (hi : Proof Δ (Internal.lower k (.numeral 11)))
    (h : Proof Δ (goal a (.unary .succ d) w x)) :
    Proof Δ (goal (.binary .nodeCode k a) d w x) :=
  (congr false (binder true a _ w hi) (.refl _) (.refl _)).eqTrans
    ((binder false _ d x hi).eqTrans
      ((mapTwo .nodeCode (.refl _) h).eqTrans (binder true a d _ hi).symmEq))
end Form
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
