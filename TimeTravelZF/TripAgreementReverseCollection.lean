import TimeTravelZF.TripAgreementReverseInsert

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Reverse
open Archive.Links.Cert.Vault.Special.Support.Check
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)
open Joint (valid)
open Rename.Embed (embedded)
open Archive.Links (pointsTo)
open Origin (insMatrix colMatrix)
variable {book log vault shelf labels : Term n}

/-- Open the original matrix in source order. The archived collection
test uses the opposite order, with the representative in slot two. -/
def beforeCollect (s t m g : Term n) :=
  let w := Annotation.frame t
  valid (tagTerm 10 (tagTerm 10 (embedded (snd (Scope.bodyOf w)))))
    (tagTerm 10 (tagTerm 10 g)) (boardFor s t) (Scope.argsOf w)
    (shift m (width (Annotation.page t)))

def insideCollect (s t m u v a b f g : Term n) :=
  valid f g (boardFor s t) (push a (push u (Env.obj (Annotation.frame t))))
    (push v (push b (shift m (width (Annotation.page t)))))

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def collection (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (old : Proof Δ (beforeCollect s t m g))
    (outer : Proof Δ (agrees (boardFor s t) u v))
    (inner : Proof Δ (agrees (boardFor s t) a b)) :
    let mat := colMatrix (snd (Scope.bodyOf (Annotation.frame t)))
    Proof Δ (insideCollect s t m u v a b mat g) := by
  have openedBoth := Joint.enter (Joint.enter old inner) outer
  exact flipValid (Relabel.collectionMatrix state hit tag (flipValid openedBoth))
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
