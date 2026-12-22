import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsLift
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

def graphMap (et : Proof Δ (.eq t a)) (eb : Proof Δ (.eq B b)) (er : Proof Δ (.eq r d))
    (ej : Proof Δ (.eq j i)) : Proof Δ (.eq (graph t B r j) (graph a b d i)) := by
  have p := mapTwo (paramCourse BodyInduction.termStep) (mapTwo .pairCode et er) eb
  exact mapOne (Source.render ZF.Bisimulation.templates)
    (mapThree .ifZero ej (mapOne .leftCode p) (mapOne .rightCode p))

def contextFrame (t f k B r j g : Term n) :
    Proof Δ (.eq (ctx (frame t f k B r j g)) (context t f B r j g)) := by
  have p : Proof Δ (.eq (frame t f k B r j g) (frame t f k B r j g)) := .refl _
  have h := restEq (restEq (restEq p))
  have i := restEq h
  have a := restEq i
  have e := headEq (restEq p)
  have b := graphMap (headEq p) (headEq h) (headEq i) (headEq a)
  have c := repMap (headEq p) (headEq a)
  exact mapTwo .nodeCode (mapThree .ifZero e b c)
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl _) (mapThree .ifZero e c b)) (restEq a))

def extract (h : Proof Δ (valid P z (frame t f k B r j g) v)) :
    Proof Δ (validAt P z (context t f B r j g) v) :=
  .conjIntro h.conjLeft (Opening.trans (contextFrame _ _ _ _ _ _ _).symmEq (.refl _) h.conjRight)

def seedData (f : Term n) (ht : Proof Δ (Bounds.inTerm k t)) (hj : Proof Δ (Internal.lower .one j))
    (can : Proof Δ (NumberLift.canonical g)) (rows : Proof Δ (args k (.numeral 2) g)) :
    Proof Δ (data (seed t f k j g)) :=
  dataFrame _ ht (withinSelf _) (withinSelf _) hj can (argsMap (.refl _)
    ((mapTwo .add (.refl _) (diffSelf _)).eqTrans (addZero _)) (.refl _) rows)

def prove {M : Machine} (C : Cases P M) (z f : Term n)
    (ht : Proof Δ (Bounds.inTerm k t)) (hj : Proof Δ (Internal.lower .one j))
    (can : Proof Δ (NumberLift.canonical g)) (rows : Proof Δ (args k (.numeral 2) g)) :
    Proof Δ (validAt P z (context t f (BodyInduction.twice t) (BodyInduction.twice t) j g)
      (run M t f k j g)) :=
  extract (execute (nextData raised) C z (seedData f ht hj can rows))

def valueEq (t : Term n) :
    Proof Δ (.eq (.unary valuePair t)
      (BodyInduction.entry BodyInduction.termStep t (BodyInduction.twice t) (BodyInduction.twice t))) := by
  let ρ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have e : Proof Δ (.eq (.app (.proj 0) ρ) t) := .equation (.proj 0 ρ)
  have q := (binaryComp .mul _ _ ρ (constantAt 2 _) e).eqTrans (BodyInduction.twiceEq t)
  exact binaryComp (paramCourse BodyInduction.termStep) _ _ ρ (binaryComp .pairCode _ _ ρ e q) q

def rootGraph (t j : Term n) :
    Proof Δ (.eq (graph t (BodyInduction.twice t) (BodyInduction.twice t) j)
      (TreeScan.rendered (choose j (fst (.unary valuePair t)) (snd (.unary valuePair t))))) :=
  mapOne (Source.render ZF.Bisimulation.templates)
    (mapThree .ifZero (.refl _) (mapOne .leftCode (valueEq t).symmEq) (mapOne .rightCode (valueEq t).symmEq))

def rootZero (t : Term n) :
    Proof Δ (.eq (graph t (BodyInduction.twice t) (BodyInduction.twice t) .zero)
      (TreeScan.rendered (fst (.unary valuePair t)))) :=
  (rootGraph t .zero).eqTrans (mapOne (Source.render ZF.Bisimulation.templates) (zeroBranch _ _))

def rootOne (t : Term n) :
    Proof Δ (.eq (graph t (BodyInduction.twice t) (BodyInduction.twice t) .one)
      (TreeScan.rendered (snd (.unary valuePair t)))) :=
  (rootGraph t .one).eqTrans (mapOne (Source.render ZF.Bisimulation.templates) (succBranch _ _ _))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
