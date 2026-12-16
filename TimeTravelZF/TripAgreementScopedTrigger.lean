import TimeTravelZF.TripAgreementScopedTail

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
open Archive.Links.Cert.Vault.Special.Support.Check
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)
open Joint (valid)
open Rename.Embed (embedded)
open Archive.Links (pointsTo)
open Origin (insMatrix colMatrix)
variable {book log vault shelf labels : Term n}

def insertionStart (ok : Proof Δ (Mixed.ready s t h (Env.obj w) m))
    (sc : Proof Δ (Scope.shape w)) (fit : Proof Δ (Scope.oneArg (rep w) (Scope.argsOf w) (Scope.bodyOf w)))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    let mat := insMatrix (Scope.bodyOf w)
    Proof Δ (valid mat mat (boardFor s t) (push u (Env.obj w)) (push v (Reverse.rightEnv t m))) := by
  have orig := once (restored ok sc) (Proof.conjRight fit)
  have left := Reverse.flipValid (Relabel.insertAt sc fit (Reverse.flipValid (Joint.enter orig wit)))
  have both := Relabel.insertMatrix (Env.get (Reverse.rightEnv t m) .zero) (.conjRight fit) left
  exact Reverse.resetRight (mapTwo .nodeCode (.refl v) (Reverse.splitCaller ok sc)) both

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def left (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 3))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    let body := Reverse.leftBody (insMatrix (Scope.bodyOf (Annotation.frame t)))
    Proof Δ (Reverse.opened s t m u v body body) := by
  have sc := (state.left hit tag).reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjLeft (.conjRight form)) (Proof.conjRight tag)
  have mat := insertionStart ok sc fit wit
  have atom := Relabel.readLeft state hit tag ok wit
  exact Joint.join atom (Reverse.negate mat)

def right (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 4))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    let body := Reverse.rightBody (insMatrix (Scope.bodyOf (Annotation.frame t)))
    Proof Δ (Reverse.opened s t m u v body body) := by
  have sc := (state.right hit tag).reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjLeft (.conjRight (.conjRight form))) (Proof.conjRight tag)
  have mat := insertionStart ok sc fit wit
  have atom := Relabel.readRight state hit tag ok wit
  exact Joint.join (.conjLeft atom) (Joint.join mat (Reverse.negate (.conjRight atom)))

def inner (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (outer : Proof Δ (agrees (boardFor s t) u v))
    (inside : Proof Δ (agrees (boardFor s t) a b)) :
    let mat := colMatrix (snd (Scope.bodyOf (Annotation.frame t)))
    Proof Δ (Reverse.underTwo s t m u v a b (targetJoin (joinCode 1 .zero (.numeral 2)) mat)) :=
  Reverse.innerBody state hit tag ok
    (collectInitial ok (state.collection hit tag).1.frame (.conjRight tag)) outer inside
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
