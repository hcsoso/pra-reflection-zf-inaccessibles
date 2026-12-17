import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSlots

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

def preserve (N g s x i a k : Term n) : Proof Δ (slotsAt N g s x i a k) := by
  let A := slotsAt (rise N) (rise g) (rise s) (rise x) (rise i) (rise a) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (free _ _ _ _) (.imp (.eq _ _)
      (.conj (.imp (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,slotsAt,retained,tracked,stage,execute,pads,Birth.action,push,Birth.amount,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero]
      exact slotsStart N g s x i a
    · simp only [A,slotsAt,retained,tracked,stage,execute,pads,Birth.action,push,Birth.amount,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,atSuccessor,stepRise,Fin.cases_zero]
      exact .impIntro (slotsStep (branchAssumption A))
  simpa only [A,slotsAt,retained,tracked,stage,execute,pads,Birth.action,push,Birth.amount,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero] using Proof.allElim k law

def slots (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s))) (i a : Term n) :
    Proof Δ (retained s (padded N g s) i a) :=
  .impElim (.impElim (preserve N g s (Anchor.index s g) i a (remainingPads s)) (.conjIntro ok (.refl _)))
    (fitOfGap ((addZero _).eqTrans (Proof.impElim (zeroCases _) pos).symmEq))

def reserveAt (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (prior : Reserve Δ N s y t i b c u v r) :
    Reserve Δ N (padded N g s) y t i b c u v r :=
  ⟨⟨.impElim (.conjLeft (slots ok pos _ _)) prior.live.key,
     .impElim (.conjLeft (slots ok pos _ _)) prior.live.mark,prior.live.shape⟩,
    .impElim (.conjRight (slots ok pos _ _)) prior.page,prior.origin,prior.full,prior.creditBound⟩

def returnAt (x : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (live : Proof Δ (Denials.live N s y t i b c u v f)) :
    Return Δ N (offered N g s x) y t i b c u v y :=
  Birth.later (Anchor.index s g) .one
    (Birth.preserve x .one (reserveAt ok pos (Denials.unpack (.conjLeft live)))) (Denials.positive f)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
