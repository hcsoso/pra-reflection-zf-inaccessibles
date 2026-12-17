import TimeTravelZF.TripAgreementWidthUnary
import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicActive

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

variable {tape : Term n}

def enter (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
    (clr : Proof Δ (Seal.Clear.state s log))
    (check : Proof Δ (Seal.Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (en : Proof Δ (enabled witnessRule Replace.scanner x ctx))
    (moves : Moves Δ op arg labels tape ((source driver).budget p) p s log w
      (lhs (Cert.Vault.witnessValue ctx xs (argument x))) ctx xs cs)
    (step : Seal.Full.Next Δ driver gate p i R) : Proof Δ R := by
  have facts := Cert.Vault.witnessFacts en
  have shape := Proof.conjLeft facts
  have hit := memberBridge (Proof.conjLeft (Proof.conjRight facts))
  have child := Proof.conjRight (Proof.conjRight facts)
  let a := lhs (Cert.Vault.witnessValue ctx xs (argument x))
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w a))).eqTrans
    (sizeCons _ _)
  have pass := WidthScan.witnessPart (WidthScan.change shape (.refl _) width)
  have ready := Depth.ordinary (Env.extended false w a) child
    (WidthScan.change (.refl _) len.symmEq pass)
  have edge := Proof.conjLeft (Proof.conjRight (Reframe.openObject (Store.lookup old.data hit)))
  exact step ⟨Cert.Vault.witnessReady (old.run.change shape),ready,old.sites,old.past,
      witness g old.data hit moves.rows,
      Store.liveDraw _ (Anchor.index s g) .one (Store.liveObject old.live edge),
      outputBase _ (Anchor.index s g) .one (Env.objectLive old.early (.conjLeft edge))⟩
    (Seal.Clear.draw _ _ _ clr (Funding.enough old.run.funds.localBound))
    (openObject g old.data check hit moves)

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
