import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetResolve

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

namespace SetLog
open Support (clock)
open Support.Check (which)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw

def dispatchInsert (old : Running Δ driver (withSets gate) p j g s
      (Funding.terminal 18 (pair i (pair b c)) ctx) ctx pc w xs log stack trees ann refs ms cs)
    (ready : Proof Δ (readyAt labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c))
    (roof : Proof Δ (mem ctx (tagTerm 3 b))) (order : Proof Δ (mem ctx (joinCode 2 i b)))
    (denied : Proof Δ (mem ctx (neg (insertTarget i b c))))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver (withSets gate) p j R)
    (handler : ∀ {F : Formula n}, Handler (F :: Δ) driver (withSets gate) p j R) : Proof Δ R := by
  let x := Facts.pt w i
  let y := Anchor.index s g
  have joint := Proof.conjLeft ready
  have phys := Proof.conjLeft (Proof.conjRight ready)
  have archive := Proof.conjRight (Proof.conjRight ready)
  have charge := payment (Proof.conjLeft old.sites) old.data denied
  have first := Physical.above old.data (Physical.State.active phys) (State.active (Joint.book joint)) order roof
  have run := insertReturn old first denied
  have room := withinPrev (withinPrev (Funding.minimum old.run.funds.localBound))
  have book := insert x y w archive (State.sync (Joint.book joint)) room sc charge
  have sites := insertionSites (gate := gate) x y (.conjIntro old.sites old.past) charge old.early sc
  have data := insertChecked old.data joint phys old.live old.early y order roof denied charge sc
  exact continueAt sites (Store.atInsertion x y c old.data) denied data book run step handler

def dispatchCollect (old : Running Δ driver (withSets gate) p j g s
      (Funding.terminal 19 (pair a c) ctx) ctx pc w xs log stack trees ann refs ms cs)
    (ready : Proof Δ (readyAt labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c))
    (denied : Proof Δ (mem ctx (neg (collectTarget a c))))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver (withSets gate) p j R)
    (handler : ∀ {F : Formula n}, Handler (F :: Δ) driver (withSets gate) p j R) : Proof Δ R := by
  let x := Anchor.index s g
  have joint := Proof.conjLeft ready
  have phys := Proof.conjLeft (Proof.conjRight ready)
  have archive := Proof.conjRight (Proof.conjRight ready)
  have charge := payment (Proof.conjLeft old.sites) old.data denied
  have run := collectReturn old denied
  have room := withinPrev (withinPrev (Funding.minimum old.run.funds.localBound))
  have book := collect x archive room old.early sc charge
  have sites := collectionSites (gate := gate) x (.conjIntro old.sites old.past) charge old.early idx sc
  have data := collectChecked old.data joint phys old.live old.early x denied charge idx sc
  exact continueAt sites (Store.atCollection x a c old.data) denied data book run step handler

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
