import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastRecords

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

namespace Minimum.Build
open Seal
variable {tape : Term n}

def transfer (A : F) (x k : Term n) (ok : Accepts gate A)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (safe : Proof Δ (destinations (funded gate) log))
    (clr : Proof Δ (Clear.archive log))
    (active : Proof Δ (Full.active labels tape N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg (goal A)))) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    let L := Support.Check.Origin.next labels (lengthTwo k)
    let T := Support.Check.Origin.next tape (lengthTwo k)
    let dst := post N s x k
    Proof Δ (.conj (destinations (funded gate) (book z))
      (.conj (guardedLog N dst L (book z))
        (.conj (LeftPlan.pages L T N p dst (book z))
          (.conj (Store.state N p dst (book z) (savedPackets z) (savedProofs z) w ctx xs ann refs ms cs)
            (Ledger.checks L N p dst (book z) (savedPackets z) (savedProofs z) ctx xs cs))))) := by
  have left := Proof.conjLeft active
  have ready := Proof.conjLeft left
  have guard := generationGuard A x k budget store denied
    (Proof.conjIntro clr (Proof.conjRight (Proof.conjRight ready)))
  have pages := generationPages A x k budget store denied (.conjRight (.conjRight left))
  exact .conjIntro (keepDestinations A x k ok budget store (.conjLeft safe) (.conjRight safe) denied)
    (.conjIntro guard (.conjIntro pages (original A x k budget store (.conjLeft ready) denied)))

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
