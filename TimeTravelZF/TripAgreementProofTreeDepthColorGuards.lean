import TimeTravelZF.TripAgreementProofTreeDepthColorMatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Color
open Ledger (related)

namespace Picture

def pivotTime (h : Proof Δ (coherent s)) (mark : Proof Δ (valid s d))
    (past : Proof Δ (Travel.slot (fst s) (Travel.stamp d) u))
    (pivot : Proof Δ (Travel.slot (fst u) j v)) (hit : Proof Δ (Travel.slot (history d) j w))
    (key : Proof Δ (Travel.slot (dots s) x a)) (eq : Proof Δ (same s w x)) :
    Proof Δ (.eq (Travel.stamp v) (Travel.stamp a)) := by
  have pos : Proof Δ (Travel.slot (dots (view s u)) j v) :=
    (mapTwo Lists.lookup (Archive.points s u) (.refl _)).eqTrans pivot
  have e := changePage (Inputs.value past) (read mark (Grid.inside hit))
  have match₁ := Ledger.transitive (Proof.conjRight (Proof.conjRight e))
    (Ledger.reflex s (Inputs.value hit))
  have match₂ := Proof.conjRight (Proof.conjRight (pairRead h eq))
  have total := Ledger.transitive match₁ match₂
  exact (mapOne .leftCode (mapOne .rightCode (Inputs.value pos).symmEq)).eqTrans
    ((Proof.conjRight total).eqTrans (mapOne .leftCode (mapOne .rightCode (Inputs.value key))))

def trip (guards : Travel.Guards Δ N s x z y t j a b c d u v w)
    (old : Proof Δ (coherent s)) (past : Proof Δ (coherent (view s u)))
    (here : Proof Δ (all s)) (there : Proof Δ (all (view s u))) :
    Proof Δ (coherent (result s a d u v j z)) := by
  have mark := get here guards.mark
  have time := pivotTime old mark guards.past guards.pivot guards.image guards.key guards.identified
  have pos : Proof Δ (Travel.slot (dots (view s u)) j v) :=
    (mapTwo Lists.lookup (Archive.points s u) (.refl _)).eqTrans guards.pivot
  exact Color.trip _ _ old past (paired (get there pos) (get here guards.key) time)
    (image mark guards.past)

end Picture
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
