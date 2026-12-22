import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCanonical
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsArgs
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program

def dataFrame (f : Term n) (ht : Proof Δ (Bounds.inTerm k t))
    (hr : Proof Δ (Internal.lower r (BodyInduction.twice t))) (hb : Proof Δ (Internal.lower B r))
    (hj : Proof Δ (Internal.lower .one j)) (cg : Proof Δ (NumberLift.canonical g))
    (hg : Proof Δ (args k (offset B r) g)) : Proof Δ (data (frame t f k B r j g)) := by
  have p : Proof Δ (.eq (frame t f k B r j g) (frame t f k B r j g)) := .refl _
  have x := headEq p
  have w := restEq (restEq p)
  have y := restEq w
  have a := restEq y
  have b := restEq a
  have e := restEq b
  have m := mapOne .succ (headEq w)
  refine .conjIntro (scopedBy (liveEq (mapOne termArity x).symmEq (needLive ht))
    (replaceBound m.symmEq (mapOne termArity x).symmEq (slotBound ht))) ?_
  exact .conjIntro (replaceBound (headEq a).symmEq (mapTwo .add x x).symmEq hr)
    (.conjIntro (replaceBound (headEq y).symmEq (headEq a).symmEq hb)
      (.conjIntro (replaceBound (.refl _) (headEq b).symmEq hj)
        (.conjIntro (NumberLift.renameCtx e cg)
          (argsMap (headEq w) (mapTwo .add (.refl _) (mapTwo .sub (headEq y) (headEq a))) e hg))))

def stepOffset (hb : Proof Δ (Internal.lower B r)) (lt : Proof Δ (Internal.lower r (.unary .succ x))) :
    Proof Δ (.conj (Internal.lower B (.unary .pred r))
      (.eq (offset B (.unary .pred r)) (.unary .succ (offset B r)))) := by
  have live : Proof Δ (nonzeroTerm r) := by
    refine .impIntro (.impElim (.succNotZero x) ?_)
    have z : Proof (.eq r .zero :: Δ) (.eq r .zero) := assumeEq
    exact endFit ((mapTwo .add (.refl _) (mapTwo .sub z.symmEq (.refl _))).eqTrans
      ((PRA.under _ lt).eqTrans z))
  have e := (zeroCases r).impElim live
  let p := Term.unary .pred r
  let d := Term.binary .sub B r
  have gap := (addSucc p d).eqTrans ((succAdd p d).symmEq.eqTrans
    ((mapTwo .add e.symmEq (.refl _)).eqTrans hb))
  have eq := (mapTwo .sub gap.symmEq (.refl p)).eqTrans (cancelFirst _ _)
  exact .conjIntro (fitOfGap gap) ((mapTwo .add (.refl _) eq).eqTrans (addSucc _ _))

def unaryData (R : Raised) (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) :
    Proof Δ (data (next s)) := by
  have a := Bounds.transport ((mapOne termArity (shapeAt h t)).eqTrans (Bounds.nextEq _)) h.conjLeft
  have q := h.conjRight
  have m := stepOffset q.conjRight.conjLeft (BodyInduction.doubleStep q.conjLeft (tailLt h))
  have p := q.conjRight.conjRight.conjRight
  exact dataFrame _ a (BodyInduction.backOne q.conjLeft (tailLt h)) m.conjLeft
    (fitOfGap (zeroAdd _)) ((Object.liftCtx _).impElim p.conjLeft)
    (argsMap (.refl _) m.conjRight (.refl _) (raiseArgs R p.conjRight))

def forkData (R : Raised) (h : Proof Δ (data s)) (ht : Proof Δ (Bounds.inTerm (width s) x))
    (lt : Proof Δ (Internal.lower (term s) (.unary .succ x))) (hj : Proof Δ (Internal.lower .one j)) :
    Proof Δ (data (fork s x j)) := by
  have q := h.conjRight
  have l := BodyInduction.doubleStep q.conjLeft lt
  have m := stepOffset q.conjRight.conjLeft l
  have d := stepOffset m.conjLeft (prevAllowance l)
  have p := q.conjRight.conjRight.conjRight
  have e := BodyInduction.reduced (Δ := Δ) (rem s)
  exact dataFrame _ ht (BodyInduction.backTwo q.conjLeft lt)
    (replaceBound (.refl _) e.symmEq d.conjLeft) hj
    ((Object.liftCtx _).impElim ((Object.liftCtx _).impElim p.conjLeft))
    (argsMap (.refl _) ((mapTwo .add (.refl _) (mapTwo .sub (.refl _) e)).eqTrans
      (d.conjRight.eqTrans (mapOne .succ m.conjRight))) (.refl _) (raiseArgs R (raiseArgs R p.conjRight)))

def nextData (R : Raised) : Next where
  succ := unaryData R
  binary := by
    intro n j Δ s lo hi h t
    have pair : Proof Δ (.conj (Bounds.inTerm (width s) (Descend.lhs s))
        (Bounds.inTerm (width s) (Descend.rhs s))) := by
      have e := mapOne termArity (bothAt h t)
      match j with
      | 3 => exact Bounds.splitAt (e.eqTrans (Bounds.plusEq _ _)) h.conjLeft
      | 4 => exact Bounds.splitAt (e.eqTrans (Bounds.timesEq _ _)) h.conjLeft
      | 0 | 1 | 2 | _+5 => omega
    exact .conjIntro (forkData R h pair.conjLeft (lhsLt h t) (withinSelf _))
      (forkData R h pair.conjRight (rhsLt h t) (fitOfGap (zeroAdd _)))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
