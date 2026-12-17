import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealIssueOrder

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
namespace Seal.IssueOrder

def run (N k : Term n) (h : Proof Δ (Bank.above s x i)) :
    Proof Δ (claim N s x i k) := by
  let A := claim (rise N) (rise s) (rise x) (rise i) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
      (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,claim,Steps.valid,Steps.config,Inputs.passes,Inputs.bad,stage,ins,pair,
        Bank.above,boundedEdge,Internal.lower,mem,count,size,dots,Birth.below,diagram,fst,snd,
        Travel.slot,Anchor.point,plus,Formula.instantiate,Formula.subst,Term.subst_ternary,
        Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact start N h
    · simp only [A,claim,Steps.valid,Steps.config,Inputs.passes,Inputs.bad,stage,ins,pair,
        Bank.above,boundedEdge,Internal.lower,mem,count,size,dots,Birth.below,diagram,fst,snd,
        Travel.slot,Anchor.point,plus,atSuccessor,Formula.subst,Term.subst_ternary,
        Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (branchAssumption (claim (rise N) (rise s) (rise x) (rise i) (.var 0))))
  simpa only [A,claim,Steps.valid,Steps.config,Inputs.passes,Inputs.bad,stage,ins,pair,
        Bank.above,boundedEdge,Internal.lower,mem,count,size,dots,Birth.below,diagram,fst,snd,
        Travel.slot,Anchor.point,plus,Formula.instantiate,Formula.subst,Term.subst_ternary,
        Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k law

def issued (N k : Term n) (h : Proof Δ (Bank.above s x i)) :
    let t := output N s x (.unary .succ k)
    Proof Δ (.conj (Steps.valid t (count s) k) (boundedEdge t (plus (count s) k) i)) := by
  let l := Term.unary .succ k
  have ds := prepareDots (Δ := Δ) N s x l
  have top := Proof.conjRight h
  have pre := Bank.certify (transferEdge ds (prepareDown N s x l) (.conjLeft h))
    ((mapTwo Lists.lookup ds (.refl _)).eqTrans (.conjLeft top)) (.conjRight top)
  have block := run N k pre
  have len := mapOne Lists.size ds
  have edge := TriggerDraw.shiftEdge (mapTwo .add len (.refl _)) (.refl _)
    (Proof.conjLeft (Proof.conjRight block))
  exact .conjIntro (finish N l (move (.refl _) len.symmEq (.conjLeft block)))
    (growLoop.edges l (loopZero _ _) edge)

def supply (N k : Term n) (h : Proof Δ (Bank.safe s x))
    (link : Proof Δ (boundedEdge s (Bank.top x) i)) :
    let t := output N s (Bank.base x) (.unary .succ k)
    Proof Δ (.conj (Steps.valid t (count s) k) (boundedEdge t (plus (count s) k) i)) := by
  have block := issued N k (Proof.conjLeft (Proof.conjRight h))
  exact .conjIntro (.conjLeft block) (Floyd.orderTrans (Floyd.drawClosed _ _ _ _)
    (.conjRight block) (Birth.stable _ _ _ link))

end Seal.IssueOrder
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
