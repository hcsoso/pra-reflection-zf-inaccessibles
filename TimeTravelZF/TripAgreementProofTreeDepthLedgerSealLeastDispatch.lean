import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastOffer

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

def dispatchLeast (A : F) (t : Num) (ok : Accepts gate A)
    (old : Running Δ driver (funded gate) p i g s (Funding.terminal 26 (operands A t a) ctx)
      ctx pc w xs log stack trees ann refs ms cs)
    (clr : Proof Δ (Clear.archive log))
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (hit : Proof Δ (mem ctx (val (form (A.instN t)))))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver (funded gate) p i R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver (funded gate) p i R) : Proof Δ R := by
  have paid := payment (Proof.conjLeft old.sites) old.data denied
  have budget : Proof Δ (funds A ((source driver).budget p) s w) :=
    .conjIntro paid (.conjIntro old.early (.conjIntro bound old.live))
  let k := Truth.value w t
  let x := Anchor.index s g
  have checks := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft active))
  have issued := generationActive A x k ok budget old.data (.conjIntro old.sites old.past) clr active denied
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight issued))
  have post := Proof.conjRight (Proof.conjRight (Proof.conjRight issued))
  have request := emitMinimum A t g a pc budget old.data checks denied hit
  have run := trip A t old.run.site.sync (enough old.run.funds.localBound)
    (Proof.conjLeft old.sites) old.data denied (Proof.conjLeft request)
  have stackRows := Store.current (Proof.conjLeft (build A x k budget old.data checks denied))
  have yes := premiseAt rows (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft post))) hit
  have data := Proof.conjRight (offerFromStack A t yes stackRows)
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  let N := (source driver).budget p
  let z := generation A N s x k d w c log stack trees
  let y := pick ctx xs (val (form (A.instN t)))
  let no := recordAt d (count (mid N s x (lengthTwo k))) w k
  have drawn := offerDrawing A w k y no (proofs z) (numberBody A t rows post hit)
  exact Full.respond (.conjLeft (.conjRight issued)) (.conjLeft issued) rows post denied
    (.refl _) (.conjIntro data (.conjLeft drawn)) (.conjLeft (.conjRight drawn))
    (.conjRight (.conjRight drawn)) run step special

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
