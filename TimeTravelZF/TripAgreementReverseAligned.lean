import TimeTravelZF.TripAgreementReverseCollection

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

def rightEnv (t m : Term n) := shift m (width (Annotation.page t))

def splitCaller (ok : Proof Δ (Mixed.ready s t h (Env.obj w) m))
    (sc : Proof Δ (Scope.shape w)) :
    let y := rightEnv t m
    Proof Δ (.eq y (push (Env.get y .zero) (tl y))) := by
  let y := rightEnv t m
  have here := Grid.inside (Relabel.firstRep sc)
  have flag := (mapTwo getDefault (Proof.conjRight ok) (.refl .zero)).eqTrans (Joint.marked here)
  have there := Joint.present flag
  have atZero : Proof Δ (inRange y .zero) :=
    replaceBound (Rows.movedSize _ (.refl _)).symmEq (.refl _) there
  have e := dropZero (Δ := Δ) y
  exact e.symmEq.eqTrans ((slotCell (available atZero)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapOne .rightCode (mapOne .pred e))))

def resetRight (e : Proof Δ (.eq y w)) (old : Proof Δ (valid f g s x w)) :
    Proof Δ (valid f g s x y) :=
  .conjIntro (Pass.bindings (.refl _) e (.conjLeft old))
    (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.conjRight old))

def uncompiled (s t m : Term n) :=
  let w := Annotation.frame t
  let body := tagTerm 10 (tagTerm 10 (embedded (snd (Scope.bodyOf w))))
  valid body body (boardFor s t) (Scope.argsOf w) (tl (rightEnv t m))

def underTwo (s t m u v a b f : Term n) :=
  valid f f (boardFor s t) (push a (push u (Env.obj (Annotation.frame t))))
    (push b (push v (rightEnv t m)))

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def aligned (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (old : Proof Δ (uncompiled s t m))
    (outer : Proof Δ (agrees (boardFor s t) u v))
    (inner : Proof Δ (agrees (boardFor s t) a b)) :
    let mat := colMatrix (snd (Scope.bodyOf (Annotation.frame t)))
    Proof Δ (underTwo s t m u v a b mat) := by
  have sc := (state.collection hit tag).1.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) (Proof.conjRight tag)
  have openedBoth := Joint.enter (Joint.enter old inner) outer
  have leftDone := flipValid (Relabel.collectionMatrix state hit tag (flipValid openedBoth))
  have done := Relabel.collectMatrix (Env.get (rightEnv t m) .zero) (.conjRight (.conjRight fit)) leftDone
  exact resetRight (mapTwo .nodeCode (.refl b) (mapTwo .nodeCode (.refl v) (splitCaller ok sc))) done

def innerBody (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m))
    (old : Proof Δ (uncompiled s t m))
    (outer : Proof Δ (agrees (boardFor s t) u v))
    (inner : Proof Δ (agrees (boardFor s t) a b)) :
    let mat := colMatrix (snd (Scope.bodyOf (Annotation.frame t)))
    Proof Δ (underTwo s t m u v a b (targetJoin (joinCode 1 .zero (.numeral 2)) mat)) :=
  Joint.join (Relabel.readInner state hit tag ok outer inner)
    (aligned state hit tag ok old outer inner)
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
