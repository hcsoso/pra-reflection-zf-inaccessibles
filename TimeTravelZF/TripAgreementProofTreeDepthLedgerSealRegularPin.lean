import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularCandidate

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

def carry (N g s x y k : Term n) : Proof Δ (carries N g s x y k) := by
  let A := carries (rise N) (rise g) (rise s) (rise x) (rise y) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (free _ _ _ _) (.imp (candidateFree _ _ _)
      (.imp (.eq _ _) (candidateFree _ _ _)))) ?_ ?_
    · simp only [A,carries,candidate,pinGuard,ceilingsAt,nonzeroTerm,Formula.neg,tracked,stage,execute,pads,Birth.action,push,
      Birth.amount,Birth.pin,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero]
      exact first N g s x y
    · simp only [A,carries,candidate,pinGuard,ceilingsAt,nonzeroTerm,Formula.neg,tracked,stage,execute,pads,Birth.action,push,
      Birth.amount,Birth.pin,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,atSuccessor,stepRise,Fin.cases_zero]
      exact .impIntro (carryStep (branchAssumption (carries (rise N) (rise g) (rise s)
        (rise x) (rise y) (.var 0))))
  simpa only [A,carries,candidate,pinGuard,ceilingsAt,nonzeroTerm,Formula.neg,tracked,stage,execute,pads,Birth.action,push,
      Birth.amount,Birth.pin,controls,Anchor.valid,Anchor.track,Anchor.index,Anchor.initial,Anchor.span,Anchor.total,Anchor.point,boundedEdge,Internal.lower,mem,Travel.slot,count,size,dots,Birth.below,diagram,fst,snd,pair,plus,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst,Formula.instantiate,dropRise,Fin.cases_zero] using Proof.allElim k law

def remainingPads (s : Term n) := Term.unary .pred (amount s)
def padded (N g s : Term n) := stage N s (Anchor.index s g) (remainingPads s)

def pinReady (ok : Proof Δ (Anchor.valid N g s)) (room : Proof Δ (Reindex.room s))
    (base : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (allow : Proof Δ (pinGuard s y (pin s))) :
    Birth.DrawReady Δ (padded N g s) y := by
  have pos := positiveOf (withinPrev room)
  have eq := Proof.impElim (zeroCases _) pos
  have start : Proof Δ (candidate s y .zero) :=
    .conjIntro base (.conjIntro allow (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _)))))
  have endPoint := Proof.impElim (Proof.impElim (Proof.impElim
    (carry N g s (Anchor.index s g) y (remainingPads s)) (.conjIntro ok (.refl _))) start)
    (fitOfGap ((addZero _).eqTrans eq.symmEq))
  have allowed := Proof.conjLeft (Proof.conjRight endPoint)
  have roof := Proof.impElim (Proof.conjRight (Proof.conjRight endPoint)) (positiveOf (Birth.predLower room))
  exact ⟨.conjLeft endPoint,roof,liveEq (lastUnit ok pos).symmEq (.succNotZero .zero),
    .impIntro (PRA.under _ (.impIntro (.conjRight (.conjRight
      (.impElim (PRA.under _ allowed) (branchAssumption _))))))⟩

def moves (g s y : Term n) :=
  let x := Anchor.index s g
  push (TriggerDraw.twice x) (push (Birth.action y .one) (pads x (remainingPads s)))
def wholeTape (g s y : Term n) :=
  let x := Anchor.index s g
  push (TriggerDraw.twice x) (push (Birth.action y .one) (history g x (remainingPads s)))
def pinned (N g s y : Term n) := output N (padded N g s) y .one
def offered (N g s y : Term n) := output N (pinned N g s y) (Anchor.index s g) (.numeral 2)

def play (ok : Proof Δ (Anchor.valid N g s)) (room : Proof Δ (Reindex.room s))
    (large : Proof Δ (Internal.lower N (.numeral 2)))
    (base : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (allow : Proof Δ (pinGuard s y (pin s))) :
    Multi.Played Δ N g s (moves g s y) (wholeTape g s y) (offered N g s y) := by
  have pos := positiveOf (withinPrev room)
  have path := Proof.conjLeft (Proof.conjRight (padding ok pos))
  have anchor := fromTrack (Proof.conjRight (Proof.conjLeft path))
  have atBase := replaceBound (.refl _) (mapOne .succ (Proof.conjRight path)) (Proof.conjLeft anchor.edge)
  have start := (played ok pos).draw (pinReady ok room base allow) (Proof.succNotZero .zero)
  exact start.draw (Birth.afterReset y (.succNotZero .zero) atBase (lastUnit ok pos) large)
    (.succNotZero .one)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
