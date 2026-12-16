import TimeTravelZF.TripAgreementProofTreeReframeBuild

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Context (usable)
open Inputs (pick)
open Exit (neg)
open Cert (sent)

theorem quantifierFree (N p s log stack trees y ctx xs ann refs ms cs : Term n) :
    QuantifierFree (state N p s log stack trees y ctx xs ann refs ms cs) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def current (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (checks N p s log y ctx xs cs) :=
  .conjLeft (.conjRight (.conjRight old))

def enter (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (head : Proof Δ (usable N p s log y f x c)) :
    let z := pointer c
    Proof Δ (state N p s log stack trees y (push f ctx) (push x xs)
      (push (noteAt z) ann) (push (refAt z) refs) (push z ms) (push c cs)) := by
  have pages := Proof.conjLeft old
  have rows := Proof.conjRight pages
  have data := Proof.conjRight old
  have packetRow := Inputs.change (.refl _) (.refl _) (Reframe.samePacket y (Proof.conjLeft head))
    (ProofTree.active (Reframe.exactFrame head))
  exact .conjIntro (.conjIntro (.conjLeft pages)
    (.conjIntro (Inputs.extend (.conjLeft rows) packetRow)
      (.conjIntro (Inputs.extend (.conjLeft (.conjRight rows)) (Track.Batch.mirrorIn false f (.refl _)))
        (Inputs.extend (.conjRight (.conjRight rows)) (Track.Batch.mirrorIn true f (.refl _))))))
    (.conjIntro (.conjLeft data) (.conjIntro (Context.add (current old) head)
      (Context.linkedAdd (.conjRight (.conjRight data)) (.refl _) f)))

def restoreTail (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (site : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (Links.context r) (Annotation.deps t) (notes r) (children r)
      (Env.get stack (Links.number r)) (Env.get trees (Links.number r))) := by
  have pages := Proof.conjLeft (Proof.conjLeft old)
  have archive := Proof.conjLeft (Proof.conjRight old)
  have data := fetch archive site
  exact .conjIntro (.conjIntro (Pages.trip _ _ _ _ _ _ pages)
    (returnTail _ _ _ _ _ _ (Pages.fetch pages site)))
    (.conjIntro (trip _ _ _ _ _ _ archive)
      (.conjIntro (Context.reframe (Context.branchEnv _ _) (Move.restore _ _ _ _ _ (.conjLeft data)))
        (.conjRight data)))

/-- The argument may have just been constructed and need not occur in the context. -/
def invoke (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    let z := pointer out
    Proof Δ (state N p (Mixed.boardFor s t) log stack trees (Context.resume t)
      (push (sourceF r) (Links.context r)) (push (sent (origin t) x) (Annotation.deps t))
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft old)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  have e := Context.sameSelection rows (Proof.conjRight (Proof.conjRight (Proof.conjRight old))) denied
  exact enter (restoreTail old site) (Context.retarget (.conjLeft e) (.conjRight e)
    (Context.applyAt (Context.select (current old) denied) arg))
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
