import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullRespond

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
namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)

open SetLog (insertionSites collectionSites)

def dispatchInsert (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver (withSets gate) p j g s
      (Funding.terminal 18 (pair i (pair b c)) ctx) ctx pc w xs log stack trees ann refs ms cs)
    (full : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c))
    (roof : Proof Δ (mem ctx (tagTerm 3 b))) (order : Proof Δ (mem ctx (joinCode 2 i b)))
    (denied : Proof Δ (mem ctx (neg (insertTarget i b c))))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver (withSets gate) p j R)
    (handler : ∀ {F : Formula n}, Handler (F :: Δ) driver (withSets gate) p j R) : Proof Δ R := by
  let x := Facts.pt w i
  let y := Anchor.index s g
  have ready := Proof.conjLeft (Proof.conjLeft full)
  have joint := Proof.conjLeft ready
  have phys := Proof.conjLeft (Proof.conjRight ready)
  have archive := Proof.conjRight (Proof.conjRight ready)
  have charge := payment (Proof.conjLeft old.sites) old.data denied
  have first := Physical.above old.data (Physical.State.active phys) (Ledger.State.active (Joint.book joint)) order roof
  have run := insertReturn old first denied
  have room := withinPrev (withinPrev (Funding.minimum old.run.funds.localBound))
  have book := SetLog.insert x y w archive (Ledger.State.sync (Joint.book joint)) room sc charge
  have sites := insertionSites (gate := gate) x y (.conjIntro old.sites old.past) charge old.early sc
  have post := registerInsert x y c old.data full book
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft post))
  have pos := Proof.conjLeft (completed ((source driver).budget p) y first).right
  have calls := insertCallers x y log p old.early old.live pos (Joint.diag J) charge sc
    (SetNumbers.agreement (leftIndependent _ sc)) (SetNumbers.agreement (rightIndependent _ sc))
  refine respond (c := insertProof ((source driver).budget p) s y log w i b c)
    (Clear.special _ _ _ _ _ _ _ _ _ _ (Clear.special _ _ _ _ _ _ _ _ _ _ clr))
    sites (Store.atInsertion x y c old.data) post denied (Support.Check.Origin.insertKey i b c)
    (insertVerified _ first (Joint.diag J) (.conjLeft calls) (.conjRight calls)) ?_ ?_ run step handler
  · exact Tree.object (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
      (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
        (Tree.combine (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
          (Tree.leaf (by decide) (inactive (j := 1) (by decide))))))
  · exact Geometry.object (Geometry.combine (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
      (Geometry.combine (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
        (Geometry.combine (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
          (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide))))))

def dispatchCollect (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver (withSets gate) p j g s
      (Funding.terminal 19 (pair a c) ctx) ctx pc w xs log stack trees ann refs ms cs)
    (full : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c))
    (denied : Proof Δ (mem ctx (neg (collectTarget a c))))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver (withSets gate) p j R)
    (handler : ∀ {F : Formula n}, Handler (F :: Δ) driver (withSets gate) p j R) : Proof Δ R := by
  let x := Anchor.index s g
  have ready := Proof.conjLeft (Proof.conjLeft full)
  have joint := Proof.conjLeft ready
  have archive := Proof.conjRight (Proof.conjRight ready)
  have charge := payment (Proof.conjLeft old.sites) old.data denied
  have run := collectReturn old denied
  have room := withinPrev (withinPrev (Funding.minimum old.run.funds.localBound))
  have book := SetLog.collect x archive room old.early sc charge
  have sites := collectionSites (gate := gate) x (.conjIntro old.sites old.past) charge old.early idx sc
  have post := registerCollect x a c old.data full book
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft post))
  have call := collectionCaller x log p old.early old.live (Joint.diag J) charge idx sc
    (SetNumbers.agreement (collectionIndependent _ _ sc))
  refine respond (c := collectProof ((source driver).budget p) s x log w a c)
    (Clear.special _ _ _ _ _ _ _ _ _ _ clr)
    sites (Store.atCollection x a c old.data) post denied (Support.Check.Origin.collectionKey a c)
    (collectVerified _ (Joint.diag J) call) ?_ ?_ run step handler
  · exact Tree.object (Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  · exact Geometry.object (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
