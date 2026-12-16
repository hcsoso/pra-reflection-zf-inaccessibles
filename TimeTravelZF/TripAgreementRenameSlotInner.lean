import TimeTravelZF.TripAgreementRenameSlotSource

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open Archive.Links.Cert.Vault.Special.Support.Check
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)
open Joint (valid)

/-- Keep the old right field, moving it one position down in each
environment. The new left field is the new pair of witnesses. -/
def prependWitness (old : Proof Δ (valid (joinCode 1 i j) (joinCode 1 a b) s x y))
    (wit : Proof Δ (agrees s u v)) :
    Proof Δ (valid (joinCode 1 .zero (.unary .succ j)) (joinCode 1 .zero (.unary .succ b))
      s (push u x) (push v y)) := by
  have atom := pairElim 1 (by decide) (Proof.conjLeft old)
  have scopeProof := pairElim 1 (by decide) (Proof.conjRight old)
  have flags := Joint.forced (Proof.conjRight scopeProof)
  have L := lookupFirst (Δ := Δ) u x
  have R := lookupFirst (Δ := Δ) v y
  have A := consSlot u (available (Joint.present (Proof.conjLeft flags)))
  have B := consSlot v (available (Joint.present (Proof.conjRight flags)))
  exact .conjIntro (pairIntro 1 (by decide)
    (Occurrence.transport (Inputs.value L).symmEq (Inputs.value R).symmEq wit)
    (Occurrence.transport (Inputs.value A).symmEq (Inputs.value B).symmEq (.conjRight atom)))
    (Joint.scopedPair 1 (by decide) (Grid.inside L) (Grid.inside A) (Grid.inside R) (Grid.inside B))

open Archive.Links (pointsTo)
variable {book log vault shelf labels : Term n}

def readInner (state : Origin.State Δ N p s book log vault shelf labels)
    (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (outer : Proof Δ (agrees (boardFor s t) u v))
    (inner : Proof Δ (agrees (boardFor s t) a b)) :
    let atom := joinCode 1 .zero (.numeral 2)
    let B := width (Annotation.page t)
    Proof Δ (valid atom atom (boardFor s t) (push a (push u (Env.obj (Annotation.frame t))))
      (push b (push v (shift m B)))) :=
  prependWitness (insertAtom 1 (by decide) ok (state.collection hit tag).1.frame outer) inner
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
