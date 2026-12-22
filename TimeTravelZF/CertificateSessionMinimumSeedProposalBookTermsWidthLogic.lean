import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidthLabels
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

open Uniform.Fields.SeedScanner
open BodyInduction (entry termStep)
open BodyInduction.Scope (next3)
open Descent.Width (wide fits)
open NumberLift (fixed)
namespace Check

def positive (a g d : Term n) : Proof Δ (wide d (Terms.positive a g)) := Width.clash _ _ _
def negative (g : Term n) (ha : Label Δ d a) : Proof Δ (wide d (Terms.negative a g)) :=
  Width.double _ _ ha.fit (Width.clash _ _ _)
def combine (g : Term n) (ha : Label Δ d a) (hb : Label Δ d b)
    (l : Proof Δ (wide d v)) (r : Proof Δ (wide d w)) :
    Proof Δ (wide d (Terms.combine a b g v w)) :=
  Width.fork _ _ _ ha.fit hb.fit (Width.keep _ _ l) (Width.keep _ _ r)

def pairCut (g : Term n) (ha : Label Δ d a) (hb : Label Δ d b) (h : Proof Δ (wide d v)) :
    Proof Δ (wide d (Terms.pairCut a b g v)) :=
  Width.cut (ha.both hb.neg).fit h
    (combine _ ha hb.neg (positive _ _ _) (negative _ hb)) _

def triple (g : Term n) (ha : Label Δ d a) (hb : Label Δ d b)
    (hc : Label Δ d c) (h : Proof Δ (wide d v)) :
    Proof Δ (wide d (Terms.triple a b c g v)) :=
  Width.cut ((ha.both hb).both hc.neg).fit h
    (combine _ (ha.both hb) hc.neg (combine _ ha hb (positive _ _ _) (positive _ _ _)) (negative _ hc)) _

def four (g : Term n) (ha : Label Δ d a) (hb : Label Δ d b)
    (hc : Label Δ d c) (he : Label Δ d e) (h : Proof Δ (wide d v)) :
    Proof Δ (wide d (Terms.four a b c e g v)) :=
  Width.cut (ha.both (hb.both (hc.both he.neg))).fit h
    (combine _ ha (hb.both (hc.both he.neg)) (positive _ _ _)
      (combine _ hb (hc.both he.neg) (positive _ _ _)
        (combine _ hc he.neg (positive _ _ _) (negative _ he)))) _

end Check

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
