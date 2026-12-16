import TimeTravelZF.TripAgreementRenameMatrix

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

open Rename.Embed (embedded)
open Archive.Links (pointsTo)
open Origin (insMatrix colMatrix)
variable {book log vault shelf labels : Term n}

def insertAt (sc : Proof Δ (Scope.shape w))
    (fit : Proof Δ (Scope.oneArg (rep w) (Scope.argsOf w) (Scope.bodyOf w)))
    (old : Proof Δ (valid g (embedded (Scope.bodyOf w)) s x (push a (Scope.argsOf w)))) :
    Proof Δ (valid g (insMatrix (Scope.bodyOf w)) s x (push a (Env.obj w))) := by
  have e := mapTwo .nodeCode (Proof.refl a) (PairRange.nonempty (Proof.conjLeft sc)).symmEq
  have h := insertMatrix (rep w) (Proof.conjRight fit) old
  exact .conjIntro (Pass.bindings (.refl _) e (.conjLeft h))
    (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.conjRight h))

def collectAt (sc : Proof Δ (Scope.shape w)) (tag : Proof Δ (.eq (which w) (.numeral 5)))
    (old : Proof Δ (valid g (embedded (snd (Scope.bodyOf w))) s x (push a (push b (Scope.argsOf w))))) :
    Proof Δ (valid g (colMatrix (snd (Scope.bodyOf w))) s x (push b (push a (Env.obj w)))) := by
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  have e := mapTwo .nodeCode (Proof.refl b) (mapTwo .nodeCode (Proof.refl a)
    (PairRange.nonempty (Proof.conjLeft sc)).symmEq)
  have h := collectMatrix (rep w) (Proof.conjRight (Proof.conjRight fit)) old
  exact .conjIntro (Pass.bindings (.refl _) e (.conjLeft h))
    (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.conjRight h))

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def leftMatrix (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 3))
    (old : Proof Δ (valid g (embedded (Scope.bodyOf (Annotation.frame t))) z x
      (push a (Scope.argsOf (Annotation.frame t))))) :
    let fr := Annotation.frame t
    Proof Δ (valid g (insMatrix (Scope.bodyOf fr)) z x (push a (Env.obj fr))) := by
  have sc := (state.left hit tag).reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  exact insertAt sc (.impElim (.conjLeft (.conjRight form)) (.conjRight tag)) old

def rightMatrix (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 4))
    (old : Proof Δ (valid g (embedded (Scope.bodyOf (Annotation.frame t))) z x
      (push a (Scope.argsOf (Annotation.frame t))))) :
    let fr := Annotation.frame t
    Proof Δ (valid g (insMatrix (Scope.bodyOf fr)) z x (push a (Env.obj fr))) := by
  have sc := (state.right hit tag).reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  exact insertAt sc (.impElim (.conjLeft (.conjRight (.conjRight form))) (.conjRight tag)) old

def collectionMatrix (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 5))
    (old : Proof Δ (valid g (embedded (snd (Scope.bodyOf (Annotation.frame t)))) z x
      (push a (push b (Scope.argsOf (Annotation.frame t)))))) :
    let fr := Annotation.frame t
    Proof Δ (valid g (colMatrix (snd (Scope.bodyOf fr))) z x (push b (push a (Env.obj fr)))) :=
  collectAt (state.collection hit tag).1.frame (.conjRight tag) old
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
