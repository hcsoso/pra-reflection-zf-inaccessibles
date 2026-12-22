import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenCells
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsMachine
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

def depth (z k B r : Term n) := next3 (plus (plus k (.binary .sub B r)) z)
def level (z s : Term n) := depth z (width s) (budget s) (rem s)
def result (z s v : Term n) := wide (level z s) v

def baseSize (z k B : Term n) :
    Proof Δ (.eq (depth z k B B) (two (Width.sizeAt k z))) := by
  have e := (mapTwo .add (.refl k) (diffSelf (Δ := Δ) B)).eqTrans (addZero _)
  exact mapOne .succ (mapOne .succ ((mapOne .succ (mapTwo .add e (.refl z))).eqTrans (succAdd k z).symmEq))

def stepSize (z k : Term n) (hb : Proof Δ (Internal.lower B r)) (lt : Proof Δ (Internal.lower r (.unary .succ x))) :
    Proof Δ (.eq (depth z k B (.unary .pred r)) (.unary .succ (depth z k B r))) := by
  have e := Rename.descendDepth hb (BodyInduction.Scope.positive lt)
  have f := (mapTwo .add (.refl k) e).eqTrans (addSucc _ _)
  exact mapOne .succ (mapOne .succ (mapOne .succ ((mapTwo .add f (.refl z)).eqTrans (succAdd _ _))))

def pairSize (z k : Term n) (hb : Proof Δ (Internal.lower B r))
    (lt : Proof Δ (Internal.lower r (two x))) :
    Proof Δ (.eq (depth z k B (minusTwo r)) (two (depth z k B r))) := by
  have q := stepSize z k hb lt
  have v := stepSize z k (BodyInduction.Scope.down hb (BodyInduction.Scope.positive lt)) (prevAllowance lt)
  have e := mapTwo .add (.refl k) (mapTwo .sub (.refl B) (BodyInduction.reduced (Δ := Δ) r))
  exact (mapOne .succ (mapOne .succ (mapOne .succ (mapTwo .add e (.refl z))))).eqTrans
    (v.eqTrans (mapOne .succ q))

def unpack (z : Term n) (h : Proof Δ (result z (frame t f k B r j g) v)) :
    Proof Δ (wide (depth z k B r) v) := by
  have p : Proof Δ (.eq (frame t f k B r j g) (frame t f k B r j g)) := .refl _
  have a := restEq (restEq p)
  have b := restEq a
  have c := restEq b
  have e := mapTwo .add (headEq a) (mapTwo .sub (headEq b) (headEq c))
  exact WidthScan.change (.refl _) (mapOne .succ (mapOne .succ (mapOne .succ (mapTwo .add e (.refl z))))) h

def graphScope (z j : Term n) (ok : Proof Δ (Bounds.inTerm k t))
    (hr : Proof Δ (Internal.lower r (BodyInduction.twice t))) (hb : Proof Δ (Internal.lower B r)) :
    Proof Δ (ObjectRoom.valid (depth z k B r) (graph t B r j)) := by
  let m := pair k B
  let c := BodyInduction.Scope.terms
  let q := pairFields.right (Γ := Δ) k B
  let l := pairFields.left (Γ := Δ) k B
  have step : Prefix.Step c.test := c.step (Bounds.nullEq Bounds.termRows) BodyInduction.Scope.Values.nodes
  have h := c.extract (Prefix.run c.test step (pair t r) m)
    (BodyInduction.Scope.alter l.symmEq (.refl _) ok)
    (replaceBound (.refl _) (BodyInduction.doubleEq t).symmEq hr) (replaceBound q.symmEq (.refl _) hb)
  let d := plus k (.binary .sub B r)
  have e : Proof Δ (.eq (c.width m r) (next3 d)) :=
    mapOne .succ (mapOne .succ (mapOne .succ (mapTwo .add l (mapTwo .sub q (.refl _)))))
  have b := BodyInduction.unpack ((mapTwo (BodyInduction.pairTest BodyInduction.Scope.predicate) e.symmEq
    (mapTwo (paramCourse termStep) (.refl _) q.symmEq)).eqTrans h)
  have s : Proof Δ (BodyInduction.holds BodyInduction.Scope.predicate (next3 d) (source t B r j)) := by
    refine casesOf (zeroCases j) ?_ ?_
    · exact BodyInduction.move (Driver.chooseZero assumeEq _ _) (PRA.under _ b.conjLeft)
    · exact BodyInduction.move (posChoose assumeEq _ _) (PRA.under _ b.conjRight)
  exact ObjectRoom.Checked.extend (incBound (incBound (incBound (fitOfGap (.refl (plus d z))))))
    (EmbeddedRoom.render (BodyInduction.Scope.take s))

def variableBound (z : Term n) (h : Proof Δ (Internal.lower k (.unary .succ x))) (B r : Term n) :
    Proof Δ (Internal.lower (depth z k B r) (.unary .succ (plus x (offset B r)))) :=
  extendBound (incBound (incBound (incBound (fitOfGap (.refl (plus (plus k (.binary .sub B r)) z))))))
    (BodyInduction.Scope.variableBound h _)

def slotBoundAt (z : Term n) (h : Proof Δ (data s)) :
    Proof Δ (Internal.lower (level z s) (.unary .succ (slot s))) :=
  extendBound (BodyInduction.Scope.cover 3 _ 1 (by decide))
    (incBound h.conjRight.conjRight.conjRight.conjLeft)

end Check

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
