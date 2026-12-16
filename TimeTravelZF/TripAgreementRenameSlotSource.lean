import TimeTravelZF.TripAgreementRenameSlotAtom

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

def recodeBoth (e : Proof Δ (.eq f g)) (old : Proof Δ (ObjectWalk.compare g g s x y)) :
    Proof Δ (ObjectWalk.compare f f s x y) := by
  have p := mapTwo .pairCode e e
  exact (mapTwo (paramCourse ObjectWalk.step) (mapTwo .pairCode p p)
    (mapTwo .pairCode e (.refl _))).eqTrans old

def collectAtom (ok : Proof Δ (Mixed.ready s r h (Env.obj w) m))
    (sc : Proof Δ (Scope.shape w)) (arg : Proof Δ (Travel.slot (Scope.argsOf w) i b))
    (wit : Proof Δ (agrees (boardFor s r) u v)) :
    let B := width (Annotation.page r)
    let atom := joinCode 1 .zero (plus i (.numeral 2))
    Proof Δ (valid atom atom (boardFor s r) (push u (Env.obj w)) (push v (shift m B))) := by
  have old := openedPair 1 (by decide) ok (tailSlot sc arg) wit
  have e := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 1))
    (mapTwo .pairCode (.refl .zero) (plusTwo i))
  exact .conjIntro (recodeBoth e (.conjLeft old)) (recodeBoth e (.conjRight old))

open Archive.Links (pointsTo)
variable {book log vault shelf labels : Term n}

def returnedAtom (s t m u v atom : Term n) :=
  valid atom atom (boardFor s t) (push u (Env.obj (Annotation.frame t)))
    (push v (shift m (width (Annotation.page t))))

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def readLeft (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 3))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    Proof Δ (returnedAtom s t m u v (joinCode 1 .zero .one)) :=
  insertAtom 1 (by decide) ok (state.left hit tag).reply.frame wit

def readRight (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 4))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    Proof Δ (.conj (returnedAtom s t m u v (joinCode 2 .zero .one))
      (returnedAtom s t m u v (joinCode 1 .zero .one))) := by
  have sc := (state.right hit tag).reply.frame
  exact .conjIntro (insertAtom 2 (by decide) ok sc wit) (insertAtom 1 (by decide) ok sc wit)

def readCollection (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (wit : Proof Δ (agrees (boardFor s t) u v)) :
    let i := fst (Scope.bodyOf (Annotation.frame t))
    Proof Δ (returnedAtom s t m u v (joinCode 1 .zero (plus i (.numeral 2)))) := by
  have ans := state.collection hit tag
  exact collectAtom ok ans.1.frame ans.2 wit
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
