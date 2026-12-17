import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullGraphCases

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

def registerInsert (x y c : Term n)
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (book : Proof Δ (SetLog.valid N (inserted N s x y) (insertionTape labels c (Env.obj w))
      (insertLog N s x y log w c))) :
    Proof Δ (active (insertionTape labels c (Env.obj w)) (Seal.State.insertionRecords tape)
      N p (inserted N s x y) (insertLog N s x y log w c) (snoc (snoc stack .zero) .zero)
      (snoc (snoc trees .zero) .zero) ctx xs cs) := by
  have base := Proof.conjLeft (Proof.conjLeft old)
  have joint := Proof.conjLeft base
  have extra := Proof.conjRight (Proof.conjLeft old)
  have pages := Proof.conjRight extra
  have first := LeftPlan.Pages.draw pages x (.numeral 2)
    (fun e => Support.Check.Origin.stampKeep c (Env.obj w) e)
    (stampRise labels c (Env.obj w))
    (Support.Check.Origin.stampSize N x c (Env.obj w) (.conjLeft pages))
  have second := LeftPlan.Pages.plain first y (.numeral 2)
  exact .conjIntro (.conjIntro
    (.conjIntro (TriggerDraw.insertion x y c store joint)
      (.conjIntro (Physical.State.insertion x y c store joint (.conjLeft (.conjRight base))) book))
    (.conjIntro (Seal.State.insertion x y c store joint (.conjLeft extra))
      (LeftPlan.Pages.append (LeftPlan.Pages.plain (LeftPlan.Pages.append second _) y (.numeral 2)) _)))
    (.conjIntro (TapeGeometry.advance _ (blankRise _ _) (.conjLeft second)
      (LeftPlan.Pages.board second) (LeftPlan.Pages.records second)
      (TapeGeometry.advance _ (blankRise _ _) (.conjLeft first)
        (LeftPlan.Pages.board first) (LeftPlan.Pages.records first)
        (advanceTape _ (stampRise labels c (Env.obj w)) old)))
      (Geometry.State.insertion x y c store joint (.conjRight (.conjRight old))))

def registerCollect (x a c : Term n)
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (book : Proof Δ (SetLog.valid N (collected N s x) (collectionTape labels)
      (collectLog N s x log w a c))) :
    Proof Δ (active (collectionTape labels) (collectionTape tape) N p (collected N s x)
      (collectLog N s x log w a c) (snoc stack .zero) (snoc trees .zero) ctx xs cs) := by
  have base := Proof.conjLeft (Proof.conjLeft old)
  have joint := Proof.conjLeft base
  have extra := Proof.conjRight (Proof.conjLeft old)
  have first := LeftPlan.Pages.plain (.conjRight extra) x (.numeral 4)
  exact .conjIntro (.conjIntro
    (.conjIntro (TriggerDraw.collection x a c store joint)
      (.conjIntro (Physical.State.collection x a c store joint (.conjLeft (.conjRight base))) book))
    (.conjIntro (Seal.State.collection x a c store joint (.conjLeft extra))
      (LeftPlan.Pages.append (LeftPlan.Pages.plain first x (.numeral 2)) _)))
    (.conjIntro (TapeGeometry.advance _ (blankRise _ _) (.conjLeft first)
      (LeftPlan.Pages.board first) (LeftPlan.Pages.records first)
      (advanceTape _ (blankRise _ _) old))
      (Geometry.State.collection x a c store joint (.conjRight (.conjRight old))))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
