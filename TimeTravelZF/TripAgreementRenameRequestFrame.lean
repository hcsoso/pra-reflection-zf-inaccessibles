import TimeTravelZF.TripAgreementRenameRequestReplay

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
open Joint (valid)
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)

def savedHead (w a t : Term n) :
    Proof Δ (Travel.slot (Env.obj (Env.saved w a t)) .zero a) :=
  (mapTwo Lists.lookup (.conjLeft (Env.saveEq w a t)) (.refl .zero)).eqTrans
    (lookupFirst a (Env.obj w))

def identityMember (ok : Proof Δ (Mixed.ready s r h x m))
    (l : Proof Δ (inRange m i)) (q : Proof Δ (inRange m j)) :
    Proof Δ (valid (joinCode 1 i j) (joinCode 1 i j) s m m) :=
  .conjIntro (pairIntro 1 (by decide) (Mixed.reflexive ok l) (Mixed.reflexive ok q))
    (Joint.scopedPair 1 (by decide) l q l q)

def atFrame (ok : Proof Δ (Mixed.initialized s r (Env.saved w a t)))
    (q : Proof Δ (inRange (Env.obj (Env.saved w a t)) j))
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s
      (Env.obj (Env.saved w a t)) (Env.obj (Env.saved w a t)))) :
    let m := Env.obj (Env.saved w a t)
    Proof Δ (request f g s m m .zero j .zero j) :=
  .conjIntro old (identityMember ok (Grid.inside (savedHead w a t)) q)

/-- The concrete head stored in the trigger frame is recovered on
the frozen side even when a return is preceded by a draw and a copy. -/
def answerFrame (N k l d u v p z b : Term n)
    (ok : Proof Δ (Mixed.initialized s r (Env.saved w a t)))
    (q : Proof Δ (inRange (Env.obj (Env.saved w a t)) j))
    (old : Proof Δ (valid (tagTerm 10 f) (tagTerm 10 g) s
      (Env.obj (Env.saved w a t)) (Env.obj (Env.saved w a t)))) :
    let m := Env.obj (Env.saved w a t)
    let note := Archive.moved b u r
    let out := boardFor (result (output N s k l) b d u v p z) note
    Proof Δ (valid f (.binary (Commute.targetRename instantiateIndex) g .zero)
      out (push a m) (shift (shift m (width u)) (width (Annotation.page note)))) := by
  have req := atFrame ok q old
  have body := answerCopied b d u v p z (Mixed.later N k l ok) (drawRequest N k l req)
  have head := (Inputs.value (savedHead (Δ := Δ) w a t)).symmEq
  have e := mapTwo .nodeCode head (.refl (Env.obj (Env.saved w a t)))
  have maskEq := mapTwo (Lists.transform (.proj 1)) e (.refl .one)
  exact .conjIntro (Pass.bindings e (.refl _) (.conjLeft body))
    (Pass.bindings maskEq (.refl _) (.conjRight body))
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
