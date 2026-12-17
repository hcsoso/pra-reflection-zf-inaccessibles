import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullUnpack
import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicChecks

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

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

open Seal
variable {tape : Term n}

/-- Transfer the current context only. Archives and physical board have
not yet moved when the witness is placed on the new context. -/
def active (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (old : Proof Δ (Full.active labels tape N p s log stack trees ctx xs cs))
    (step : Moves Δ op arg labels tape N p s log y a ctx xs cs) :
    Proof Δ (Full.active labels tape N p s log stack trees
      (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  have plan := Proof.conjLeft old
  have set := Proof.conjLeft plan
  have J := Proof.conjLeft set
  have G := Joint.guard J
  have D := Joint.sound J
  have L := Joint.book J
  have P := Proof.conjLeft (Proof.conjRight set)
  have S := Proof.conjLeft (Proof.conjRight plan)
  have H := Proof.conjRight (Proof.conjRight old)
  have updated : Proof Δ (Ledger.checks labels N p s log stack trees
      (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) :=
    .conjIntro (.conjIntro (.conjLeft G) (inspectRows base (.conjRight G) step.inspect))
      (.conjIntro (.conjIntro (.conjLeft D) (deepRows base (.conjRight D) step.deep))
        (.conjIntro (Ledger.State.sync L) (.conjIntro (Ledger.State.boards L)
          (.conjIntro (Ledger.State.saved L) (ledgerRows base (Ledger.State.active L) step.ledger)))))
  refine .conjIntro (.conjIntro (.conjIntro updated (.conjIntro ?_ (.conjRight (.conjRight set))))
    (.conjIntro ?_ (.conjRight (.conjRight plan)))) (.conjIntro (.conjLeft (.conjRight old)) ?_)
  · exact .conjIntro (Physical.State.board P) (.conjIntro (Physical.State.saved P)
      (physicalRows base (Physical.State.active P) step.physical))
  · exact .conjIntro (Seal.State.sync S) (.conjIntro (Seal.State.saved S)
      (sealRows base (Seal.State.active S) step.sealedRows))
  · exact .conjIntro (Geometry.State.saved H) (geometryRows base (Geometry.State.active H) step.geometry)

def openObject (g : Term n)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (check : Proof Δ (Full.active labels tape N p s log stack trees ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d)))
    (step : Moves Δ op arg labels tape N p s log y (lhs (Exit.get ctx xs (tagTerm 10 d))) ctx xs cs) :
    let x := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    Proof Δ (Full.active (Support.Check.Origin.next labels .one) (Support.Check.Origin.next tape .one)
      N p (output N s (Anchor.index s g) .one) log stack trees
      (push d (imageOf Commute.targetLift ctx)) (push (rhs x) xs) (push c (cells op arg ctx))) := by
  have tree := Store.lookup old hit
  have body := Proof.conjRight (Proof.conjRight (Reframe.openObject tree))
  have rows := Context.add (Store.current (extend old step.rows)) body
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  have I := Inspect.unpackObject (Proof.conjLeft tree) (Inspect.select (.conjRight (Joint.guard J)) hit)
  have D := Deep.unpackObject (Proof.conjLeft tree) (Deep.select (.conjRight (Joint.sound J)) hit)
  have L := TreeCheck.unpackObject (Proof.conjLeft tree)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
  have P := Physical.unpackObject (Proof.conjLeft tree)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
  have S := Seal.Tree.unpackObject (Proof.conjLeft tree)
    (Seal.Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft check)))) hit)
  have H := Geometry.unpackObject (Proof.conjLeft tree)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight check))) hit)
  exact Full.draw (Anchor.index s g) .zero
    (Full.add (active (Store.current old) check step) I D L P S H) rows

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
