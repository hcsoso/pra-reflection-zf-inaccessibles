import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularPropagation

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

set_option maxHeartbeats 2000000 in
def iterate (N g s x labels tape p log stack trees w ctx xs ann refs ms cs k : Term n) : Proof Δ (through N g s x labels tape p log stack trees w ctx xs ann refs ms cs k) := by
  let A := through (rise N) (rise g) (rise s) (rise x) (rise labels) (rise tape) (rise p) (rise log) (rise stack) (rise trees) (rise w) (rise ctx) (rise xs) (rise ann) (rise refs) (rise ms) (rise cs) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (Regular.free _ _ _ _) (.imp (.eq _ _) (.imp
      (qf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (qf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))) ?_ ?_
    · simp only [A,through,substHolds,extend,tracked,stage,execute,pads,Birth.action,push,Birth.amount,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero]
      exact beginAt N g s x labels tape p log stack trees w ctx xs ann refs ms cs
    · simp only [A,through,substHolds,extend,tracked,stage,execute,pads,Birth.action,push,Birth.amount,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,atSuccessor,stepRise,Fin.cases_zero]
      exact .impIntro (step (branchAssumption A))
  simpa only [A,through,substHolds,extend,tracked,stage,execute,pads,Birth.action,push,Birth.amount,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero] using Proof.allElim k law

def carry (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (old : Proof Δ (holds N s labels tape p log stack trees w ctx xs ann refs ms cs)) :
    let k := remainingPads s
    Proof Δ (holds N (padded N g s) (extend labels k) (extend tape k) p log stack trees w ctx xs ann refs ms cs) :=
  .impElim (.impElim (.impElim (iterate N g s (Anchor.index s g) labels tape p log stack trees w ctx xs ann refs ms cs (remainingPads s))
    (.conjIntro ok (.refl _))) (fitOfGap ((addZero _).eqTrans (Proof.impElim (zeroCases _) pos).symmEq))) old

def endLabels (l s : Term n) :=
  Support.Check.Origin.next (Support.Check.Origin.next (extend l (remainingPads s)) .one) (.numeral 2)

def offer (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (old : Proof Δ (holds N s labels tape p log stack trees w ctx xs ann refs ms cs)) :
    Proof Δ (holds N (offered N g s y) (endLabels labels s) (endLabels tape s)
      p log stack trees w ctx xs ann refs ms cs) :=
  advance (Anchor.index s g) .one (advance y .zero (carry ok pos old))

end Snapshot

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
