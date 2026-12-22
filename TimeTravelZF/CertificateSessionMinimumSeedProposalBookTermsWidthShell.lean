import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenChoose
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidthBook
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

def readLink (a b c x y g : Term n) (px : Label Δ d x) (py : Label Δ d y)
    (p : Proof Δ (wide d v)) (q : Proof Δ (wide d w)) (r : Proof Δ (wide d u)) :
    Proof Δ (wide d (Shell.linkRead a b c x y g v w u)) :=
  Opening.Width.unpack _ _ _ (Opening.Width.unpack _ _ _
    (Width.cut py.fit (Width.cut px.fit (Width.keep _ _ r) (Width.keep _ _ p) _)
      (Width.keep _ _ q) _))

def giveLink (x y g : Term n) (pa : Label Δ d a) (pb : Label Δ d b) (pc : Label Δ d c)
    (p : Proof Δ (wide d v)) (q : Proof Δ (wide d w)) (r : Proof Δ (wide d u)) :
    Proof Δ (wide d (Shell.linkGive a b c x y g v w u)) :=
  Width.fork _ _ _ pa.fit (pb.both pc).fit (Width.keep _ _ p)
    (Width.fork _ _ _ pb.fit pc.fit (Width.keep _ _ q) (Width.keep _ _ r))

def keepContext (a g l : Term n) :
    Proof Δ (.eq (TreeScan.ctx (Evaluation.lower (keepTree a g l))) (Opening.C g)) :=
  (lowerContext _).eqTrans
    ((TreeScan.ctxMap (Opening.cell 1 (AddressCode.pack a) g l)).eqTrans (cellContext _ _ _ _ _))

def unaryChild (h : Proof Δ (data s)) (p : Proof Δ (result z (next s) v)) :
    Proof Δ (wide (.unary .succ (level z s)) v) :=
  WidthScan.change (.refl _) (stepSize _ _ h.conjRight.conjRight.conjLeft
    (BodyInduction.doubleStep h.conjRight.conjLeft (tailLt h))) (unpack z p)

def pairChild (h : Proof Δ (data s)) (p : Proof Δ (result z (fork s x i) v)) :
    Proof Δ (wide (two (level z s)) v) :=
  WidthScan.change (.refl _) (pairSize _ _ h.conjRight.conjRight.conjLeft
    (BodyInduction.doubleStep h.conjRight.conjLeft (tailLt h))) (unpack z p)

def readTree (t j a g : Term n) (child : Proof Δ (wide (.unary .succ d) v)) :
    Proof Δ (wide d (Terms.readTree t j a g v)) := Width.single _ _ child

def giveTree (t j g : Term n) (ht : Proof Δ (NumberLift.term x)) (h : Label Δ (.unary .succ d) a)
    (child : Proof Δ (wide (.unary .succ d) v)) :
    Proof Δ (wide d (Terms.giveTree x t j a g v)) :=
  Width.choose _ _ _ ht h.fit (keepContext _ _ _) (Width.keep _ _ child)

def unary (h : Proof Δ (data s)) (t : Proof Δ (tag s 2)) (p : Proof Δ (result z (next s) v)) :
    Proof Δ (result z s (unaryNode s v)) := by
  have fa := (Label.transfer (unaryEq h t).symmEq (graphLabel z h)).child
  have ht := termFixed (Bounds.transport ((mapOne termArity (shapeAt h t)).eqTrans (Bounds.nextEq _)) h.conjLeft)
  have lt := slotBoundAt z h
  have child := unaryChild h p
  have r := repLabel ht (incBound (fitOfGap (Δ := Δ) (zeroAdd (level z s))))
  exact wideChoice _
    (readTree _ _ _ _ (Opening.Width.unpack _ _ _
      (Width.cut r.fit (succApply false _ ht lt fa.right) (Width.keep _ _ child) _)))
    (giveTree _ _ _ ht fa (Width.fork _ _ _ fa.left.fit fa.right.fit
      (Width.keep _ _ child) (succApply true _ ht lt fa.right)))

end Check

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
