import TimeTravelZF.CertificateWitnessVariable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open TreeScan.Travel (fst snd pair)
open Walk (Action)
open Recover (fresh)
open Descent (room normalize give take source depth bump bumpNext bumpZero keyEq)

def scope (m d : Term n) := Descent.room (fst m) d
def tuple (m : Term n) := snd (snd m)
def usable (m : Term n) := expression (fst (snd m)) (tuple m)

structure Spec where
  ar : Program 1
  tr : Program 2
  logical : Bool

def terms : Spec := ⟨termArity, Projected.termP, false⟩
def atoms : Spec := ⟨atomArity, Projected.atomP, true⟩
def forms : Spec := ⟨formulaArity, Projected.formP, true⟩

namespace Spec
variable (c : Spec)

def act (d t x : Term n) :=
  if c.logical then Action.form (.inst t) d x else Action.term (.inst t) d x

def readAt (y d x : Term n) := c.act (.unary .succ d) y (.binary c.tr x (.unary .succ d))
def actual (y d x : Term n) := c.act d fresh (c.readAt (up y) d x)
def output (y d x : Term n) := Formula.eq (c.actual y d x) (c.readAt y d x)

def actMove {t u : Term n} (e : Proof Δ (.eq d v)) (f : Proof Δ (.eq t u))
    (g : Proof Δ (.eq x y)) : Proof Δ (.eq (c.act d t x) (c.act v u y)) := by
  unfold act
  split
  · exact mapThree (Substitution.scanWith Substitution.formulaStep) g e f
  · exact mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step) g e f)

def readMove {t u : Term n} (f : Proof Δ (.eq t u)) (ed : Proof Δ (.eq d v))
    (ex : Proof Δ (.eq x y)) : Proof Δ (.eq (c.readAt t d x) (c.readAt u v y)) :=
  c.actMove (mapOne .succ ed) f (mapTwo c.tr ex (mapOne .succ ed))

def move {t u : Term n} (f : Proof Δ (.eq t u)) (ed : Proof Δ (.eq d v))
    (ex : Proof Δ (.eq x y)) (h : Proof Δ (c.output t d x)) : Proof Δ (c.output u v y) :=
  (c.actMove ed (.refl fresh)
    (c.readMove (mapTwo Shift.expr f (.refl .zero)) ed ex)).symmEq.eqTrans
    (h.eqTrans (c.readMove f ed ex))

end Spec

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen