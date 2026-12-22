import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidth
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

structure Label (Δ : List (Formula n)) (d a : Term n) where
  fixed : Proof Δ (NumberLift.fixed a)
  scope : Proof Δ (ObjectRoom.valid d a)

namespace Label

def fit (h : Label Δ d a) : Proof Δ (fits d a) := Width.formula h.fixed h.scope

def transfer (e : Proof Δ (.eq b a)) (h : Label Δ d a) : Label Δ d b :=
  ⟨NumberLift.rewrite e h.fixed, ObjectRoom.move e h.scope⟩

def neg (h : Label Δ d a) : Label Δ d (deny a) :=
  ⟨NumberLift.neg h.fixed, Bounds.transport (ObjectRoom.neg _).symmEq h.scope⟩

def both (h : Label Δ d a) (k : Label Δ d b) : Label Δ d (targetJoin a b) :=
  ⟨NumberLift.both h.fixed k.fixed, ObjectRoom.joinValid h.scope k.scope⟩

def left (h : Label Δ d (targetJoin a b)) : Label Δ d a :=
  ⟨(NumberLift.parts ((Opening.both a b).symmEq.eqTrans h.fixed)).conjLeft,
    (Bounds.splitAt (ObjectRoom.join a b) h.scope).conjLeft⟩

def right (h : Label Δ d (targetJoin a b)) : Label Δ d b :=
  ⟨(NumberLift.parts ((Opening.both a b).symmEq.eqTrans h.fixed)).conjRight,
    (Bounds.splitAt (ObjectRoom.join a b) h.scope).conjRight⟩

def bind (h : Label Δ (.unary .succ d) a) : Label Δ d (tagTerm 10 a) :=
  ⟨NumberLift.obj h.fixed, ObjectRoom.bind h.scope⟩

def child (h : Label Δ d (tagTerm 10 a)) : Label Δ (.unary .succ d) a :=
  ⟨NumberLift.body ((Opening.unary 10 (Consistency.form10 a)).symmEq.eqTrans h.fixed),
    ObjectRoom.child h.scope⟩

def orient (f : Bool) (h : Label Δ d a) (k : Label Δ d b) : Label Δ d (Terms.orient f a b) := by
  cases f
  · exact h
  · exact k
end Label

def graphLabel (z : Term n) (h : Proof Δ (data s)) :
    Label Δ (level z s) (graph (term s) (budget s) (rem s) (slot s)) :=
  ⟨graphFixed _ _ h.conjLeft h.conjRight.conjLeft,
    graphScope _ _ h.conjLeft h.conjRight.conjLeft h.conjRight.conjRight.conjLeft⟩

def repLabel (ht : Proof Δ (NumberLift.term t)) (lt : Proof Δ (Internal.lower d (.unary .succ j))) :
    Label Δ d (rep t j) := by
  have z := incBound (fitOfGap (Δ := Δ) (zeroAdd d))
  have r := Bounds.transport (ObjectRoom.row t .zero).symmEq (ObjectRoom.locate z)
  have s := ObjectRoom.move (sameRaw (.unary .succ j) .zero).symmEq
    (EmbeddedRoom.render (Clauses.atomScope 0 (by decide) (incBound lt) z))
  exact ⟨repFixed ht j, ObjectRoom.bind (ObjectRoom.joinValid r s)⟩

def wideEq (e : Proof Δ (.eq x y)) (h : Proof Δ (wide d y)) : Proof Δ (wide d x) :=
  WidthScan.change (mapOne lowerCode (ContextRead.move e)).symmEq (.refl _) h

def wideChoice (f : Term n) (l : Proof Δ (wide d x)) (r : Proof Δ (wide d y)) :
    Proof Δ (wide d (choose f x y)) :=
  casesOf (zeroCases f) (wideEq (Driver.chooseZero assumeEq _ _) (PRA.under _ l))
    (wideEq (posChoose assumeEq _ _) (PRA.under _ r))

end Check

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
