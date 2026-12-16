import TimeTravelZF.LinkCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def evidencePair (a b : Term n) := tagTerm 2 (pair a b)

def sendPair (a b k : Term n) : Proof Δ (.eq (.binary sendCode (evidencePair a b) k)
    (evidencePair (.binary sendCode a k) (.binary sendCode b k))) := by
  let addr := evidencePair a b
  let ys := input addr (.binary (paramTable Env.sendStep) addr k) k
  have e : Proof Δ (.eq (.app (.proj 0) ys) addr) := .equation (.proj 0 ys)
  have tag := (firstEq e).eqTrans (headEq _ _)
  have body := (moreEq e).eqTrans (tailEq _ _)
  have fstEq := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys))
    (firstField body)).eqTrans (paramRead Env.sendStep k (leftSmaller (.numeral 2) a b))
  have sndEq := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys))
    (secondField body)).eqTrans (paramRead Env.sendStep k (rightSmaller (.numeral 2) a b))
  refine (courseEquation Env.sendStep addr k).eqTrans ?_
  unfold Env.sendStep
  exact binaryComp .nodeCode _ _ ys tag (skipLt 1 1 _ tag (skipLt 2 0 _ tag
    (takeLt 2 _ tag (binaryComp .pairCode _ _ ys fstEq sndEq))))

def firstPair (ctx xs d a b k : Term n) :
    Proof Δ (selected (push (tagTerm 9 d) ctx) (push (.binary sendCode (evidencePair a b) k) xs)
      (tagTerm 9 d) (evidencePair (.binary sendCode a k) (.binary sendCode b k))) :=
  (newest ctx xs (tagTerm 9 d) (.binary sendCode (evidencePair a b) k)).eqTrans
    (mapOne .succ (sendPair _ _ _))

variable {driver : Program 4}

def openPairAt (state : Funding.Ready Δ driver p i g s (unaryCell 3 d ctx l) pc w xs)
    (sel : Proof Δ (selected ctx xs (tagTerm 9 d) (evidencePair a b))) :
    Funding.Ready Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l pc w (push a (push b xs)) := by
  have room := enough state.funds.localBound
  have sync := state.site.sync.forward (Reindex.unpackStep (d := d) (ctx := ctx) (l := l)
    (pc := pc) (w := w) state.site.sync.state room sel)
  exact ⟨⟨sync,Placement.unary (u := tagTerm 3 d) (ctx := ctx) state.site.here⟩,
    Funding.unary (u := tagTerm 3 d) (ctx := ctx) state.funds (afterBirth _ g .one room)⟩

def openReturned (state : Funding.Ready Δ driver p i g s
    (unaryCell 3 d (push (tagTerm 9 d) ctx) l) pc w
    (push (.binary sendCode (evidencePair a b) k) xs)) :
    Funding.Ready Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l pc w
      (push (.binary sendCode a k) (push (.binary sendCode b k)
        (push (.binary sendCode (evidencePair a b) k) xs))) :=
  openPairAt state (firstPair ctx xs d a b k)

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
