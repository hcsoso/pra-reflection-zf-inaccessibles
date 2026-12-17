import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularInvariant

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

def run (N g s x k : Term n) : Proof Δ (claim N g s x k) := by
  let A := claim (rise N) (rise g) (rise s) (rise x) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (free _ _ _ _) (.imp (.eq _ _) (.conj (.eq _ _)
      (.conj (free _ _ _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))) ?_ ?_
    · simp only [A,claim,status,tracked,stage,history,execute,pads,Birth.action,push,Birth.amount,Birth.pin,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero]
      exact start N g s x
    · simp only [A,claim,status,tracked,stage,history,execute,pads,Birth.action,push,Birth.amount,Birth.pin,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,atSuccessor,stepRise,Fin.cases_zero]
      exact .impIntro (advance (branchAssumption (claim (rise N) (rise g) (rise s) (rise x) (.var 0))))
  simpa only [A,claim,status,tracked,stage,history,execute,pads,Birth.action,push,Birth.amount,Birth.pin,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero] using Proof.allElim k law

def padding (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    let x := Anchor.index s g
    let k := Term.unary .pred (amount s)
    Proof Δ (status N g s x k) := by
  have eq := Proof.impElim (zeroCases _) pos
  exact .impElim (.impElim (run _ _ _ _ _) (.conjIntro ok (.refl _))) (fitOfGap
    ((addZero _).eqTrans eq.symmEq))

def lastUnit (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    Proof Δ (.eq (amount (stage N s (Anchor.index s g) (.unary .pred (amount s)))) .one) := by
  have prev := Proof.conjLeft (Proof.conjRight (Proof.conjRight (padding ok pos)))
  have eq := Proof.impElim (zeroCases _) pos
  have sum := (addSucc (Δ := Δ) (.unary .pred (amount s)) .zero).eqTrans (mapOne .succ (addZero _))
  exact prev.eqTrans ((mapTwo .sub (eq.eqTrans sum.symmEq) (.refl _)).eqTrans (cancelFirst _ _))

def played (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) :
    let x := Anchor.index s g
    let k := Term.unary .pred (amount s)
    Multi.Played Δ N g s (pads x k) (history g x k) (stage N s x k) := by
  have h := padding ok pos
  exact ⟨.refl _,.conjLeft h,.conjLeft (.conjLeft (.conjRight h))⟩

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
