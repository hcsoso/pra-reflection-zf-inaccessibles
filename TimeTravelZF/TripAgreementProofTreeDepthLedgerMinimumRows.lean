import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumAccess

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

namespace Minimum

def reachesLayer (N x k i : Term n) (early : Proof Δ (validAt (count s) y)) :
    Proof Δ (validAt (count (layer N (mid N s x (lengthTwo k)) i)) y) := by
  have m := (growIns.widthEq (Δ := Δ) (lengthTwo k) (beginIns N s x (lengthTwo k))).eqTrans
    (mapTwo .add (mapOne Lists.size (prepareDots N s x _)) (.refl _))
  have l := growLoop.widthEq i (loopZero (Δ := Δ) N (mid N s x (lengthTwo k)))
  exact extendBound (fitOfGap l.symmEq) (extendBound (fitOfGap m.symmEq) early)

def rowAt (N x k i : Term n) (early : Proof Δ (validAt (count s) y)) :
    let b := mid N s x (lengthTwo k)
    let v := fresh N (layer N b i)
    Proof Δ (linked (post N s x k) (pageAt N b i) v v y y y) := by
  let b := mid N s x (lengthTwo k)
  have pos := reachesLayer N x k i early
  have hit := (mapTwo Lists.lookup (freshHist N (layer N b i)) (.refl _)).eqTrans (rangeSlot pos)
  have fin := reachesLayer N x k (lengthTwo k) early
  have diag := drawDiagonal N s x (.unary .succ k) fin
  exact Agreement.link hit hit (replaceBound (pageWidth N b i).symmEq (.refl _) (withinNext pos))
    fin fin (.conjLeft (.conjRight (.conjRight diag)))

def initRows (N x k i d : Term n) (early : Proof Δ (Env.live (count s) (Env.obj w))) :
    let b := mid N s x (lengthTwo k)
    Proof Δ (ObjectWalk.Mixed.initialized (post N s x k) (note N b d w i) (savedFrame i w)) := by
  let b := mid N s x (lengthTwo k)
  let h := Env.obj (savedFrame i w)
  have eq := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame i w)))
  have live := Env.liveMap eq early
  refine .conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ (.conjIntro ?_ ?_)) (.refl _)
  · refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
    exact Rows.encode (rowAt N x k i (Env.everyIndex (PRA.under _ live) _))
  · refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
    let a := layer N b i
    let j := witness (Inputs.inspect Rows.lookupTest) (size h) (bundle (history (fresh N a)) h h h)
    have pos := reachesLayer N x k i (Env.everyIndex (PRA.under (inRange h j) live) j)
    exact Rows.lookupRow ((mapTwo Lists.lookup (freshHist N a) (.refl _)).eqTrans (rangeSlot pos))

def holdsAt (A : F) (p s x d w log ctx ann refs : Term n)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ i)))
    (paid : Proof Δ (Internal.lower N (Funding.required (goal A))))
    (early : Proof Δ (Env.live (count s) (Env.obj w))) :
    let b := mid N s x (lengthTwo k)
    Proof Δ (Track.holds N p (post N s x k) (indexRow N b d w i log (question A) ctx ann refs)
      (question A) (recordAt d (count b) w i) (note N b d w i)
      (Links.ref (size log) (question A) ctx ann refs) (savedFrame i w) (Env.obj (savedFrame i w))) := by
  let b := mid N s x (lengthTwo k)
  let a := layer N b i
  have e := Support.Check.header (Δ := Δ) (count a) (.unary .succ (count a)) (count a)
    (fresh N a) (Birth.mark N a) (pageAt N b i) (fresh N a) .zero .zero
    (savedFrame i w) (stackAt d (count b) w i)
  have eq := (mapOne .leftCode (pairFields.right (Γ := Δ) (size log)
    (pair (question A) (pair ctx (pair ann refs))))).eqTrans (pairFields.left _ _)
  exact Track.pack ⟨drawn A p s x d w log ctx ann refs lt paid,eq,.conjRight e,
    initRows N x k i d early⟩
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
