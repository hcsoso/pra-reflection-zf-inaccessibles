import TimeTravelZF.TripAgreementProofTreeDepthQuoted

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
variable {arg out : Term n}

def restoredBound (s : Term n)
    (widthEq : Proof Δ (.eq (width (Annotation.page t)) (.unary .succ (origin t))))
    (old : Proof Δ (Env.live (origin t) (Env.obj (Mixed.frameFor t)))) :
    Proof Δ (Env.live (count (Mixed.boardFor s t)) (Env.obj (Mixed.frameFor t))) := by
  have step := fitOfGap (Δ := Δ) ((addSucc (origin t) .zero).eqTrans (mapOne .succ (addZero _)))
  have room := replaceBound widthEq.symmEq (.refl _) step
  exact Env.enlarge old (extendBound (fitOfGap (countTrip _ _ _ _ _ _ _).symmEq) room)

/-- A nonzero destination supplies both the table entry and the local
credit estimate for the restored page. -/
def resumeTicket (ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p s f x t))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t)))
    (back : Synced Δ driver p i g (Mixed.boardFor s t) (Mixed.nextFor t arg)) :
    Funding.Ready Δ driver p i g (Mixed.boardFor s t) (Annotation.left t)
      (.unary .succ (counter t)) (Mixed.frameFor t) (shifted arg (origin t) (Annotation.deps t)) := by
  have rule := Proof.conjLeft (Proof.conjRight (Proof.conjRight ticket))
  have saved := Denials.rowOf (Proof.impElim rule nz)
  have kind := (fstMap (destLive (counter t) (Annotation.frame t) nz)).eqTrans (ordinaryKind _ _)
  exact ⟨⟨back.changeControl (ordinaryControl _ _ _ kind), saved.here⟩, saved.restore _ _ _ _ _ _⟩

def Running.resume (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg f)))
    (back : Store.Landing Δ driver gate p i g s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out)
    (nz : Proof Δ (nonzeroTerm (Annotation.left (pick ctx ann (neg f))))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let z := pointer out
    Running Δ driver gate p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Annotation.left t) (push (sourceF r) (Links.context r)) (.unary .succ (counter t))
      (Mixed.frameFor t) (shifted arg (origin t) (Annotation.deps t)) log stack trees
      (push (noteAt z) (notes r)) (push (refAt z) (children r))
      (push z (Env.get stack (Links.number r))) (push out (Env.get trees (Links.number r))) := by
  have call := selectedCall (Proof.conjRight (Proof.conjLeft old.data)) denied
  have c := Track.fromPending call
  have ticket := Track.currentTicket c
  have early := originFetch old.past (Proof.conjLeft (Track.useCaller c)) nz
  exact ⟨resumeTicket ticket nz back.run, .impElim (onReturn old.sites old.data denied) nz,
    old.sites, old.past, back.data, back.bindings,
    restoredBound s (.conjLeft (.conjRight ticket)) early⟩
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
