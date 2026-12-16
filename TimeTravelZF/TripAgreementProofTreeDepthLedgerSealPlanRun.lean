import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanRoute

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
namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)

def oneTrip (old : Proof Δ (Anchor.valid N g s))
    (step : Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s)
      (push (Travel.move x z y t j) .zero)) (.unary .succ (result s a d u v j z)))) :
    Multi.Played Δ N g s (push (Travel.move x z y t j) .zero)
      (push (Travel.move x z y t j) g) (result s a d u v j z) := by
  have exec := ((runCons _ _ _ _).eqTrans
    (mapThree Internal.tick (.refl _) (runNil _ _) (.refl _))).symmEq.eqTrans step
  exact (Multi.empty old).more exec (.conjIntro ((runCons _ _ _ _).eqTrans
    ((mapThree Internal.tick (.refl _) (.conjLeft old) (.refl _)).eqTrans exec))
      (Anchor.trip _ _ _ _ _ _ _ _ _ (.conjRight old)))

def invoke (run : Synced Δ driver p i g s (control w x xs))
    (nz : Proof Δ (nonzeroTerm (fst w))) (tag : Proof Δ (.eq (hd (fst w)) (.numeral 3)))
    (play : Multi.Played Δ ((source driver).budget p) g s (moves w (sealOf x)) h u)
    (ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p u f (payload s x) t)) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor u t)
      (Exit.next (tableAt p) (Mixed.frameFor t) (Annotation.deps t)
        (Records.savedArg (sealOf x)) (origin t)) := by
  have ret := Denials.useLive (Proof.conjRight (Proof.conjRight (Proof.conjRight ticket)))
  have plan := emitLeft ((source driver).budget p) p g s x xs nz tag
  have swap := mapTwo .pairCode (Proof.refl (moves w (sealOf x)))
    (mapTwo .pairCode (Proof.conjLeft ticket) (.refl (Records.savedArg (sealOf x))))
  exact Multi.finish run play ret (plan.eqTrans (mapThree afterCode (.refl _) (.refl _) swap))

def run (back : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (boundOk : Proof Δ (Match.valid labels tape ((source driver).budget p)))
    (board : Proof Δ (Color.Checked.state (Mixed.boardFor s t)))
    (D : Side Δ ((source driver).budget p) s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (lengths : Proof Δ (WidthCheck.valid (Mixed.boardFor s t)))
    (old : Proof Δ (Records.valid labels tape ((source driver).budget p) p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 3)) :
    let N := (source driver).budget p
    let x := sent (origin t) arg
    let e := sealOf x
    let a := note N s t tape x out
    let h := push (Match.leftMove (rep (Annotation.frame t)) e) (Mixed.traceFor g t)
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor h a)
      (Mixed.boardFor (dst N s t tape x) a)
      (Exit.next (tableAt p) (Mixed.frameFor a) (Annotation.deps a)
        (Records.savedArg e) (origin a)) := by
  have start := Minimum.Reply.recodeSpecial back
  have legal := Match.legal D old boundOk board guard
  have play := oneTrip (Proof.conjLeft (Proof.conjRight start.state)) (Proof.conjLeft legal)
  have call := caller D lengths old guard parts
  exact invoke start (.conjLeft back.guard) tag play (.conjLeft (.conjLeft call))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
