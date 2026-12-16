import TimeTravelZF.TripAgreementReverseInduction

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

def wrap (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare (tagTerm 8 f) (tagTerm 8 g) s x y) := by
  have L := Rename.initial (Δ := Δ) (tagTerm 8 f) (pair s (pair x y))
  have C := start (Δ := Δ) s (tagTerm 8 f) x y
  exact makeNeg (withinSelf _) (withinSelf _)
    (Pass.install (L.below (bodySmaller _ _)) (withinPrev (bodySmaller _ _)) C old)

def negate (old : Proof Δ (valid f g s x y)) :
    Proof Δ (valid (tagTerm 8 f) (tagTerm 8 g) s x y) :=
  .conjIntro (wrap (.conjLeft old)) (wrap (.conjRight old))

def beforeInsert (s t m g : Term n) :=
  let w := Annotation.frame t
  valid (tagTerm 10 (embedded (Scope.bodyOf w))) (tagTerm 10 g) (boardFor s t)
    (Scope.argsOf w) (shift m (width (Annotation.page t)))

def opened (s t m u v f g : Term n) :=
  valid f g (boardFor s t) (push u (Env.obj (Annotation.frame t)))
    (push v (shift m (width (Annotation.page t))))

def leftBody (a : Term n) := targetJoin (joinCode 1 .zero .one) (tagTerm 8 a)
def rightBody (a : Term n) := targetJoin (joinCode 2 .zero .one)
  (targetJoin a (tagTerm 8 (joinCode 1 .zero .one)))

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def left (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 3))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (old : Proof Δ (beforeInsert s t m g))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    let mat := insMatrix (Scope.bodyOf (Annotation.frame t))
    Proof Δ (opened s t m u v (leftBody mat) (leftBody g)) := by
  have atom := Relabel.readLeft state hit tag ok wit
  have mat := flipValid (Relabel.leftMatrix state hit tag (flipValid (Joint.enter old wit)))
  exact Joint.join atom (negate mat)

def right (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 4))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (old : Proof Δ (beforeInsert s t m g))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    let mat := insMatrix (Scope.bodyOf (Annotation.frame t))
    Proof Δ (opened s t m u v (rightBody mat) (rightBody g)) := by
  have atom := Relabel.readRight state hit tag ok wit
  have mat := flipValid (Relabel.rightMatrix state hit tag (flipValid (Joint.enter old wit)))
  exact Joint.join (.conjLeft atom) (Joint.join mat (negate (.conjRight atom)))
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
