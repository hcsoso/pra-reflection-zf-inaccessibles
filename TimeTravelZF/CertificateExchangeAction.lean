import TimeTravelZF.CertificateJournalClaim

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Exchange
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
open Recover (Kind ref small pos shiftLow shiftHigh)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open Walk (Action)
set_option maxHeartbeats 1500000


open TreeScan.Travel (fst snd)
def arg (m : Term n) := snd m
def usable (m : Term n) := expression (fst m) (arg m)
def scope (m d : Term n) := room (.unary .succ (fst m)) d

def action (k : Kind) (r : Action n) (d x : Term n) :=
  match k with
  | .expr => r.term d x
  | .vector => r.vector d x
  | .form => r.form d x

def congruent (k : Kind) (r : Action n) (q : Proof Δ (.eq d v)) (p : Proof Δ (.eq x y)) :
    Proof Δ (.eq (action k r d x) (action k r v y)) := by
  cases r with
  | shift =>
    cases k with
    | expr => exact mapOne .leftCode (mapTwo (scan Shift.step) p q)
    | vector => exact mapOne .rightCode (mapTwo (scan Shift.step) p q)
    | form => exact mapTwo Shift.form p q
  | inst t =>
    cases k with
    | expr => exact mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step) p q (.refl t))
    | vector => exact mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step) p q (.refl t))
    | form => exact mapThree (Substitution.scanWith Substitution.formulaStep) p q (.refl t)

def leftSide (k : Kind) (t d x : Term n) :=
  action k .shift d (action k (.inst t) d x)
def rightSide (k : Kind) (t d x : Term n) :=
  action k (.inst (up t)) d (action k .shift (.unary .succ d) x)
def law (k : Kind) (m d x : Term n) :=
  Formula.eq (leftSide k (arg m) d x) (rightSide k (arg m) d x)

def move (k : Kind) (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v))
    (h : Proof Δ (law k m d x)) : Proof Δ (law k m v y) :=
  (congruent k .shift q (congruent k (.inst (arg m)) q p)).symmEq.eqTrans
    (h.eqTrans (congruent k (.inst (up (arg m))) q (congruent k .shift (mapOne .succ q) p)))

end TimeTravelZF.Arithmetic.Certificate.Exchange
