import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackEmit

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
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

open Annotation (origin)
open Support.Check.Origin (Answer)

def freshSeal (N s t x : Term n) :=
  let q := rep (Annotation.frame t)
  issuedCode (restored N s t) (locate q x) q (yes q x)

def invokeRight (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Answer Δ ((source driver).budget p) s f t r h c .zero)
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t)))
    (ticket : let N := (source driver).budget p
              Proof Δ (Mixed.ticket N p (drawn N g s t) z
                (no (rep (Annotation.frame t)) (Cert.sent (origin t) arg)) u)) :
    let N := (source driver).budget p
    let x := Cert.sent (origin t) arg
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor (drawnHistory N g s t) u)
      (Mixed.boardFor (drawn N g s t) u)
      (Exit.next (tableAt p) (Mixed.frameFor u) (Annotation.deps u)
        (freshSeal N s t x) (origin u)) := by
  let N := (source driver).budget p
  let x := Cert.sent (origin t) arg
  let q := rep (Annotation.frame t)
  have run := Minimum.Reply.recodeSpecial old
  have start := Proof.conjLeft (Proof.conjRight run.state)
  have first := legal data.page.dots (extendBound data.paid (Denials.positive _)) board
  have play := playback data start board
  have ret := Denials.useLive (Proof.conjRight (Proof.conjRight (Proof.conjRight ticket)))
  have plan := emit4 p (Mixed.traceFor g t) x (Annotation.deps t) (.conjLeft old.guard) tag (.conjLeft first)
  have swap := mapTwo .pairCode (Proof.refl (batch q (seedAt N g s t)))
    (mapTwo .pairCode (Proof.conjLeft ticket) (.refl (freshSeal N s t x)))
  exact Multi.finish run play ret (plan.eqTrans (mapThree afterCode (.refl _) (.refl _) swap))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
