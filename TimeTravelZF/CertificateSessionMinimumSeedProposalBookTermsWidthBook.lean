import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenRecipe
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidthLogic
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

open Inaccessible.Induction.Transfer.Index (entry)
open Shape (Arg)

def variableAt (b : Bool) (g : Term n) (ht : Proof Δ (NumberLift.term t))
    (ix : Proof Δ (Internal.lower d (.unary .succ x))) (iy : Proof Δ (Internal.lower d (.unary .succ y)))
    (he : Label Δ d (.unary AuxCode.same (pair x y))) : Proof Δ (wide d (Terms.variableAt b t x y g)) := by
  have e : (varBook b).bad = Shape.wrap (varBody b) (varArgs t x y) := by cases b <;> rfl
  have p := repLabel ht ix
  have q := repLabel ht iy
  cases b
  · exact triple _ q he p (Width.build _ _ _ _ e ⟨ht,()⟩ ⟨iy,ix,()⟩)
  · exact triple _ q p he (Width.build _ _ _ _ e ⟨ht,()⟩ ⟨iy,ix,()⟩)

def emptyAt (b : Bool) (g : Term n) (ix : Proof Δ (Internal.lower d (.unary .succ x)))
    (h : Label Δ d (vacantAt x)) : Proof Δ (wide d (Terms.emptyAt b x g)) := by
  have e : (entry (emptyIndex b)).bad = Shape.wrap (emptyBody b) [Arg.object x] := by cases b <;> rfl
  have p := repLabel (NumberLift.zeroAt .zero) ix
  exact pairCut _ (h.orient b p) (p.orient b h) (Width.recipe _ _ _ _ e () ⟨ix,()⟩)

def succApply (b : Bool) (g : Term n) (ht : Proof Δ (NumberLift.term t))
    (ij : Proof Δ (Internal.lower d (.unary .succ j)))
    (h : Label Δ (.unary .succ d) (succAt (.unary .succ j))) :
    Proof Δ (wide (.unary .succ d) (Terms.succApply b t (.unary .succ j) g)) := by
  have e : (entry (succIndex b)).bad =
      Shape.wrap (succBody b) [Arg.number t,.object .zero,.object (.unary .succ j)] := by cases b <;> rfl
  have zero := incBound (fitOfGap (Δ := Δ) (zeroAdd d))
  have p := repLabel (NumberLift.next ht) (incBound ij)
  exact triple _ (repLabel ht zero) (h.orient b p) (p.orient b h)
    (Width.recipe _ _ _ _ e ⟨ht,()⟩ ⟨zero,incBound ij,()⟩)

def binaryApply (k : Nat) (lo : 3 ≤ k) (hi : k < 5) (b : Bool) (g : Term n)
    (hx : Proof Δ (NumberLift.term x)) (hy : Proof Δ (NumberLift.term y))
    (ij : Proof Δ (Internal.lower d (.unary .succ j))) (h : Label Δ (two d) (binaryAt k (two j))) :
    Proof Δ (wide (two d) (Terms.binaryApply k b x y (two j) g)) := by
  have e := binaryMatches k b x y (two j)
  have zero := incBound (fitOfGap (Δ := Δ) (zeroAdd (.unary .succ d)))
  have one := incBound (incBound (fitOfGap (Δ := Δ) (zeroAdd d)))
  have twoLt := incBound (incBound ij)
  have p := repLabel (regularBinary k lo hi hx hy) twoLt
  exact four _ (repLabel hx one) (repLabel hy zero) (h.orient b p) (p.orient b h)
    (Width.recipe _ _ _ _ e ⟨hx,hy,()⟩ ⟨one,zero,twoLt,()⟩)

def varCase (z : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 0)) :
    Proof Δ (result z s (varNode s)) := by
  have e := Bounds.variableBound (Bounds.transport (mapOne termArity (shapeAt h t)) h.conjLeft)
  have l := variableBound z e (budget s) (rem s)
  have a := Label.transfer (varEq h t).symmEq (graphLabel z h)
  exact wideChoice _ (variableAt false _ (NumberLift.variableAt _) (slotBoundAt z h) l a)
    (variableAt true _ (NumberLift.variableAt _) (slotBoundAt z h) l a)

def zeroCase (z : Term n) (h : Proof Δ (data s)) (t : Proof Δ (tag s 1)) :
    Proof Δ (result z s (zeroNode s)) := by
  have a := Label.transfer (emptyEq h t).symmEq (graphLabel z h)
  exact wideChoice _ (emptyAt false _ (slotBoundAt z h) a) (emptyAt true _ (slotBoundAt z h) a)

end Check

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
