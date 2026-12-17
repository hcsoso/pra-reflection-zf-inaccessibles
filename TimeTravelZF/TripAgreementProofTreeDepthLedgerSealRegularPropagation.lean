import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSubstitution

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

namespace Seal.Regular
open TriggerDraw

namespace Snapshot
variable {tape : Term n}
open Support.Check.Origin (blank)

def through (N g s x labels tape p log stack trees w ctx xs ann refs ms cs k : Term n) :=
  Formula.imp (tracked N g s x) (.imp (Internal.lower (amount s) (.unary .succ k))
    (.imp (holds N s labels tape p log stack trees w ctx xs ann refs ms cs) (holds N (stage N s x k) (extend labels k) (extend tape k) p log stack trees w ctx xs ann refs ms cs)))

def beginAt (N g s x labels tape p log stack trees w ctx xs ann refs ms cs : Term n) : Proof Δ (through N g s x labels tape p log stack trees w ctx xs ann refs ms cs .zero) := by
  have board := (mapOne .pred (nilRun (Δ := Δ) N s x)).eqTrans (predSucc _)
  exact .impIntro (.impIntro (.impIntro (changeBoard (PRA.under _ (PRA.under _ (PRA.under _ board.symmEq)))
    (walkZero twice labels).symmEq (walkZero twice tape).symmEq (branchAssumption _))))

def step (ih : Proof Δ (through N g s x labels tape p log stack trees w ctx xs ann refs ms cs k)) :
    Proof Δ (through N g s x labels tape p log stack trees w ctx xs ann refs ms cs (.unary .succ k)) := by
  let P := tracked N g s x
  let B := Internal.lower (amount s) (.unary .succ (.unary .succ k))
  let Q := holds N s labels tape p log stack trees w ctx xs ann refs ms cs
  have st := PRA.under B (branchAssumption (Δ := Δ) P)
  have cap := withinPrev (branchAssumption (Δ := P :: Δ) B)
  have h := Proof.impElim (Proof.impElim (run N g s x k) st) cap
  have prior := Proof.impElim (Proof.impElim (PRA.under B (PRA.under P ih)) st) cap
  have room := enough (branchAssumption B) (Proof.conjLeft (Proof.conjRight (Proof.conjRight h)))
  have can := ready (Proof.conjLeft (Proof.conjRight h)) room
  have board := (mapOne .pred (nextRun (Proof.conjLeft h) can)).eqTrans (predSucc _)
  have state := Proof.impElim (PRA.under Q prior) (branchAssumption Q)
  exact .impIntro (.impIntro (.impIntro (changeBoard (PRA.under _ board.symmEq)
    (labelsStep _ _).symmEq (labelsStep _ _).symmEq (advance x .zero state))))

end Snapshot

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
