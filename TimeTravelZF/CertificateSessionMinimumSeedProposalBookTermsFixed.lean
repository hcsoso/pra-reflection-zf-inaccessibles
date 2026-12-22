import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsLogic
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

open BodyInduction (entry termStep terms)
open Uniform.Fields.SeedScanner.Quote.Embed (imageP image imageRead)

def termFixed (h : Proof Δ (Bounds.inTerm k t)) : Proof Δ (NumberLift.term t) := by
  let m := pair k .zero
  have e := (addZero (Δ := Δ) (fst m)).eqTrans (pairFields.left k .zero)
  exact NumberLift.Signed.get0 (NumberLift.Signed.rules.termProof m .zero
    (scopedBy (needLive h) (replaceBound (mapOne .succ e.symmEq) (.refl _) (slotBound h))))

def graphFixed (B j : Term n) (h : Proof Δ (Bounds.inTerm k t))
    (hr : Proof Δ (Internal.lower r (BodyInduction.twice t))) :
    Proof Δ (NumberLift.fixed (graph t B r j)) := by
  let Q := imageP NumberLift.test
  have step : Prefix.Step (terms Q).test := (terms Q).step (Bounds.nullEq Bounds.termRows)
    (BodyInduction.Value.nodes (image NumberLift.closed))
  have b := BodyInduction.unpack ((terms Q).prove step .zero B (needLive h)
    (replaceBound (.refl _) (BodyInduction.doubleEq _).symmEq hr))
  have c : Proof Δ (BodyInduction.holds Q .zero (source t B r j)) := by
    refine casesOf (zeroCases j) ?_ ?_
    · exact BodyInduction.move (Driver.chooseZero assumeEq _ _) (PRA.under _ b.conjLeft)
    · exact BodyInduction.move ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
        (succBranch _ _ _)) (PRA.under _ b.conjRight)
  exact NumberLift.rewrite (renderOpen _) (NumberLift.take (imageRead c))

def slotCases {A : Formula n} (h : Proof Δ (Internal.lower .one j))
    (f : ∀ i : Nat, i < 2 → Proof (Formula.eq j (.numeral i) :: Δ) (.eq j (.numeral i)) →
      Proof (.eq j (.numeral i) :: Δ) A) : Proof Δ A := by
  refine casesOf (zeroCases j) (f 0 (by decide) assumeEq) ?_
  let E := Formula.eq j (.unary .succ (.unary .pred j))
  have e : Proof (E :: Δ) E := assumeEq
  have p := prevAllowance (replaceBound (.refl _) e (PRA.under E h))
  have u := endFit (replaceBound (predSucc .zero) (.refl _) p)
  exact .impElim (PRA.under E (.impIntro (f 1 (by decide) assumeEq))) (e.eqTrans (mapOne .succ u))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
