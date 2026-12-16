import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanReceive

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
def checkedStep (back : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (selected : Proof Δ (SetLog.applies (Links.target t r)))
    (archive : Proof Δ (pages labels tape ((source driver).budget p) p (Mixed.boardFor s t) log))
    (h : Proof Δ (SetLog.atReturn labels ((source driver).budget p) p s log stack trees t r arg out))
    (ok : Proof Δ (atHead labels tape s log trees t r arg out)) :
    let N := (source driver).budget p
    let x := sent (origin t) arg
    let e := sealOf x
    let a := note N s t tape x out
    let h := push (Match.leftMove (rep (Annotation.frame t)) e) (Mixed.traceFor g t)
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor h a)
      (Mixed.boardFor (dst N s t tape x) a)
      (Exit.next (tableAt p) (Mixed.frameFor a) (Annotation.deps a)
        (Records.savedArg e) (origin a)) ×
    Proof Δ (.conj (pages labels tape N p (Mixed.boardFor (dst N s t tape x) a) log)
      (Body.holds labels tape (size tape) N p (Mixed.boardFor (dst N s t tape x) a)
        log (Annotation.frame a) (sourceF (refAt (dataOf out)))
        (sent (origin a) (Records.savedArg e)) (rebuilt N s t tape x out))) := by
  have row := SetLog.fetch (Proof.conjLeft (Proof.conjRight h)) (Proof.conjLeft h) back.zero selected
  have D := row.left tag
  have guard := recover D back.zero back.back.data h ok
  have parts := SetLog.receive back.back.data h D.reply.source
  have result := step back tag selected archive h ok
  exact ⟨result.1,.conjIntro result.2 (receiveLeft D back.zero tag archive guard parts)⟩

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
