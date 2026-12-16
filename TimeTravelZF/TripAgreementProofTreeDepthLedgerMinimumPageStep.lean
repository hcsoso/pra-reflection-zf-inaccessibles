import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumViews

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

def pageLive (s : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i)))
    (funds : Proof Δ (Internal.lower N (Funding.required f))) :
    let a := layer N s i
    let j := count a
    Proof Δ (Denials.live N (board N s (loop N s k) (.unary .succ i))
      j (.unary .succ j) j (fresh N a) (Birth.mark N a) (pageAt N s i) (fresh N a) f) := by
  have pre := afterLoop (Δ := Δ) N s i
  have old := Denials.pack ⟨pre.live,pre.page,pre.origin,pre.full,extendBound pre.creditBound funds⟩
  have eq := mapOne .leftCode (mapOne .rightCode (loopNext (Δ := Δ) N s (.unary .succ i)))
  have held := Denials.rebase old
    (fun e => (mapTwo Lists.lookup eq.symmEq (.refl _)).eqTrans e)
    (fun e => (mapTwo Lists.lookup eq.symmEq (.refl _)).eqTrans e)
    (keepPage le)
  exact Archive.putBack held (Birth.liveRefl (N := N) (s := layer N s (.unary .succ i))
    (t := .zero) (a := fresh N (layer N s i)) (.conjLeft held))

def pageIssue (p s d w : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i)))
    (funds : Proof Δ (Internal.lower N (Funding.required f))) :
    Proof Δ (Mixed.ticket N p (board N s (loop N s k) (.unary .succ i)) f (recordAt d (count s) w i) (note N s d w i)) := by
  have pos := growLoop.widthEq i (loopZero (Δ := Δ) N s)
  have eq := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 6))
    (mapTwo .pairCode pos (mapTwo .pairCode (mapOne .succ pos)
      (Proof.refl (pair (savedFrame i w) (stackAt d (count s) w i)))))
  exact Mixed.changePayload eq.symmEq
    (stackTicket _ _ _ _ (pageWidth _ _ _) (pageLive s le funds))

def pageAccess (p s d w log ctx ann refs : Term n) (le : Proof Δ (Internal.lower k (lengthTwo i)))
    (funds : Proof Δ (Internal.lower N (Funding.required f))) :
    Mixed.Access Δ N p (board N s (loop N s k) (.unary .succ i)) (indexRow N s d w i log f ctx ann refs) f
      (recordAt d (count s) w i) (note N s d w i) (Links.ref (size log) f ctx ann refs) :=
  ⟨pageIssue p s d w le funds,stackHit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

def pageRow (N x k i : Term n) (early : Proof Δ (validAt (count s) y)) :
    let b := mid N s x (lengthTwo k)
    let v := fresh N (layer N b i)
    Proof Δ (linked (board N b (post N s x k) (.unary .succ i)) (pageAt N b i) v v y y y) := by
  let b := mid N s x (lengthTwo k)
  have pos := reachesLayer N x k i early
  have hit := (mapTwo Lists.lookup (freshHist N (layer N b i)) (.refl _)).eqTrans (rangeSlot pos)
  have fin := reachesLayer N x k (.unary .succ i) early
  have next := replaceBound (countNext N (layer N b (.unary .succ i)) .zero).symmEq (.refl _)
    (withinNext fin)
  let u := pageAt N b (.unary .succ i)
  have ok := replaceBound (mapOne Lists.size (Archive.points (post N s x k) u)).symmEq (.refl _) next
  have self := Birth.liveRefl (N := N) (s := layer N b (.unary .succ i)) (t := .zero)
    (Inputs.available next)
  exact Agreement.link hit hit (replaceBound (pageWidth N b i).symmEq (.refl _) (withinNext pos))
    ok ok (changeMem (Archive.graphEq _ _) self)

def pageInit (N x k i d : Term n) (early : Proof Δ (Env.live (count s) (Env.obj w))) :
    let b := mid N s x (lengthTwo k)
    Proof Δ (ObjectWalk.Mixed.initialized (board N b (post N s x k) (.unary .succ i)) (note N b d w i) (savedFrame i w)) := by
  let b := mid N s x (lengthTwo k)
  let h := Env.obj (savedFrame i w)
  have eq := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame i w)))
  have live := Env.liveMap eq early
  refine .conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ (.conjIntro ?_ ?_)) (.refl _)
  · refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
    exact Rows.encode (pageRow N x k i (Env.everyIndex (PRA.under _ live) _))
  · refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
    let a := layer N b i
    let j := witness (Inputs.inspect Rows.lookupTest) (size h) (bundle (history (fresh N a)) h h h)
    have pos := reachesLayer N x k i (Env.everyIndex (PRA.under (inRange h j) live) j)
    exact Rows.lookupRow ((mapTwo Lists.lookup (freshHist N a) (.refl _)).eqTrans (rangeSlot pos))

def pageHolds (A : F) (p s x d w log ctx ann refs : Term n)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ i)))
    (paid : Proof Δ (Internal.lower N (Funding.required (goal A))))
    (early : Proof Δ (Env.live (count s) (Env.obj w))) :
    let b := mid N s x (lengthTwo k)
    Proof Δ (Track.holds N p (board N b (post N s x k) (.unary .succ i)) (indexRow N b d w i log (question A) ctx ann refs)
      (question A) (recordAt d (count b) w i) (note N b d w i)
      (Links.ref (size log) (question A) ctx ann refs) (savedFrame i w) (Env.obj (savedFrame i w))) := by
  let b := mid N s x (lengthTwo k)
  let a := layer N b i
  have e := Support.Check.header (Δ := Δ) (count a) (.unary .succ (count a)) (count a)
    (fresh N a) (Birth.mark N a) (pageAt N b i) (fresh N a) .zero .zero
    (savedFrame i w) (stackAt d (count b) w i)
  have eq := (mapOne .leftCode (pairFields.right (Γ := Δ) (size log)
    (pair (question A) (pair ctx (pair ann refs))))).eqTrans (pairFields.left _ _)
  exact Track.pack ⟨pageAccess p b d w log ctx ann refs (withinShift lt) (grade A paid),eq,.conjRight e,
    pageInit N x k i d early⟩
def growOnPage (A : F) (p s x d w log ann refs cs : Term n)
    (lt : Proof Δ (Internal.lower (.unary .succ k) (.unary .succ j)))
    (paid : Proof Δ (Internal.lower N (Funding.required (goal A))))
    (early : Proof Δ (Env.live (count s) (Env.obj w)))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (lowerBody A).obj)))
    (live : Proof Δ (Store.live s w))
    (old : Proof Δ (Context.checks N p (board N (mid N s x (lengthTwo k)) (post N s x k) j) log (frame w j) (contextAt A j)
      (stackAt d (count (mid N s x (lengthTwo k))) w j) cs)) :
    let b := mid N s x (lengthTwo k)
    let z := recordAt d (count b) w j
    let f := question A
    let ctx := contextAt A j
    let tree := denialTree f z (frame w j) (note N b d w j) (Links.ref (size log) f ctx ann refs)
      (Env.obj (savedFrame j w))
    let next := Term.unary .succ j
    Proof Δ (Context.checks N p (board N b (post N s x k) next) (indexRow N b d w j log f ctx ann refs)
      (frame w next) (contextAt A next) (stackAt d (count b) w next)
      (snoc (retag cs w next) (rewritten (trial A j) z (frame w next) tree))) :=
  advanceRows A (.unary .succ j) (Move.append _ (nextPage old))
    (Context.useExact (.conjLeft
      (fromCaller .zero (savedCaller A j
        (pageHolds A p s x d w log (contextAt A j) ann refs lt paid early) bound
        (livePage N x (lengthTwo k) _ _ live)))))

end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
