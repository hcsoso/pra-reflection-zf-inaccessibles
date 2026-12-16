import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumTrip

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

/-- Inspect the formula and the pivot of the immutable record before
applying the rule-specific gate. -/
def funded (test : Program 1) : Program 1 :=
  let L := fun x : Program 1 => leftCode.apply₁ x
  let R := fun x : Program 1 => rightCode.apply₁ x
  let row := R (.proj 0)
  let v := L (R (L (R row)))
  let amount := L (R (R v))
  let need := Program.succ.apply₁ (gradeCode.apply₁ (L row))
  Internal.gate (Program.add.apply₂ need (Program.sub.apply₂ amount need)) amount test

structure FundingTest (Δ : List (Formula n)) (test : Program 1) (x v f : Term n) where
  intro : Proof Δ (Internal.lower (credit v) (required f)) →
    Proof Δ (.eq (.unary test x) .one) → Proof Δ (.eq (.unary (funded test) x) .one)
  elim : Proof Δ (.eq (.unary (funded test) x) .one) →
    Proof Δ (.conj (Internal.lower (credit v) (required f)) (.eq (.unary test x) .one))

private def firstOne {ys : Fin 1 → Term n} {q : Program 1}
    (e : Proof Δ (.eq (.app q ys) (pair a b))) :
    Proof Δ (.eq (.app (leftCode.apply₁ q) ys) a) :=
  (unaryComp .leftCode _ ys e).eqTrans (pairFields.left _ _)

private def secondOne {ys : Fin 1 → Term n} {q : Program 1}
    (e : Proof Δ (.eq (.app q ys) (pair a b))) :
    Proof Δ (.eq (.app (rightCode.apply₁ q) ys) b) :=
  (unaryComp .rightCode _ ys e).eqTrans (pairFields.right _ _)

def fundingTest (test : Program 1) (k f j v pc l w u ctx xs ann refs : Term n) :
    FundingTest Δ test (Mixed.item k f j v pc l w u ctx xs ann refs) v f := by
  let x := Mixed.item k f j v pc l w u ctx xs ann refs
  let ys : Fin 1 → Term n := Fin.cases x Fin.elim0
  have base : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have row := secondOne base
  have pivot := firstOne (secondOne (firstOne (secondOne row)))
  have amount := unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys pivot))
  have need := unaryComp .succ _ ys (unaryComp gradeCode _ ys (firstOne row))
  have bound := binaryComp .add _ _ ys need (binaryComp .sub _ _ ys amount need)
  exact ⟨fun h q => gateIntro bound amount h q,fun h => gateElim bound amount h⟩

def payment (safe : Proof Δ (Mixed.sites (funded gate) log))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) :
    Proof Δ (Internal.lower N (required f)) := by
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  have call := selectedCall (Proof.conjRight (Proof.conjLeft store)) denied
  have caller := Track.fromPending call
  have row := Proof.conjLeft (Track.useCaller caller)
  have src := Proof.conjRight (Proof.conjRight (Proof.conjRight row))
  have ticket := Track.currentTicket caller
  have useAt := Proof.conjRight (Proof.conjRight ticket)
  have reserve := Denials.unpack (Proof.conjLeft (Proof.conjRight useAt))
  have site := Mixed.fetch safe row
  refine casesOf (P := .eq (Annotation.left t) .zero) (Q := nonzeroTerm (Annotation.left t))
    (.impIntro (branchAssumption _)) ?_ ?_
  · have test := Proof.impElim (PRA.under _ (Proof.conjLeft site)) assumeEq
    have bound := (fundingTest gate (Links.number r) (sourceF r) (origin t) (Annotation.pivot t)
      (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
      (Annotation.deps t) (Links.notes r) (children r)).elim (Proof.conjRight test)
    exact replaceBound (PRA.under _ reserve.full) (mapOne .succ (PRA.under _ src.symmEq))
      (.conjLeft bound)
  · exact (Denials.rowOf (.impElim (PRA.under _ (.conjLeft useAt)) (branchAssumption _))).grade

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
