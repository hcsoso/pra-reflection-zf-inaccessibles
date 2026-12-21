import TimeTravelZF.CertificateExchangeReference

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


open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (slideRaise)

def meetBy (k : Kind) {l r b : Term n}
    (a₁ : Proof Δ (.eq (action k (.inst (arg m)) d x) l))
    (a₂ : Proof Δ (.eq (action k .shift d l) y))
    (b₁ : Proof Δ (.eq (action k .shift (.unary .succ d) x) r))
    (b₂ : Proof Δ (.eq (action k (.inst (up (arg m))) d r) b))
    (eq : Proof Δ (.eq y b)) :
    Proof Δ (law k m d x) :=
  ((congruent k .shift (.refl d) a₁).eqTrans a₂).eqTrans (eq.eqTrans
    ((congruent k (.inst (up (arg m))) (.refl d) b₁).eqTrans b₂).symmEq)

def meet (k : Kind) {l r : Term n}
    (a₁ : Proof Δ (.eq (action k (.inst (arg m)) d x) l))
    (a₂ : Proof Δ (.eq (action k .shift d l) y))
    (b₁ : Proof Δ (.eq (action k .shift (.unary .succ d) x) r))
    (b₂ : Proof Δ (.eq (action k (.inst (up (arg m))) d r) y)) :
    Proof Δ (law k m d x) :=
  meetBy k a₁ a₂ b₁ b₂ (.refl _)

def reference (d : Term n) (h : Proof Δ (usable m)) : Proof Δ (law .expr m d (ref d)) := by
  have low := shiftLow (TreeScan.incBound (withinSelf (Δ := Δ) d))
  have upEq := (ClaimCode.Path.Fusion.shift (withinSelf d) h).eqTrans (slideRaise d _)
  exact meet .expr (substSame _ _) upEq low (substSame _ _)

def previous (h : Proof Δ (lower d (.unary .succ x))) (m : Term n) :
    Proof Δ (law .expr m d (ref x)) :=
  meet .expr (substLow h) (shiftLow h) (shiftLow (TreeScan.extendBound (withinOf ((addSucc d .zero).eqTrans (mapOne .succ (addZero d)))) h))
    (substLow h)

def later (h : Proof Δ (lower x (.unary .succ d))) (m : Term n) :
    Proof Δ (law .expr m d (ref x)) := by
  have q := TreeScan.positiveOf (TreeScan.extendBound h
    (TreeScan.incBound (TreeScan.withinFromSub (zeroSub d))))
  have e := (zeroCases x).impElim q
  exact meet .expr (substHigh h)
    ((shiftHigh (TreeScan.prevAllowance h)).eqTrans (mapTwo .nodeCode (.refl _) e.symmEq))
    (shiftHigh h) ((substHigh (TreeScan.incBound (withinPrev h))).eqTrans
      (mapTwo .nodeCode (.refl _) (predSucc _)))

def atRef (d x : Term n) (ok : Proof Δ (usable m)) : Proof Δ (law .expr m d (ref x)) := by
  refine casesOf (Internal.compare d x) ?_ (later (PairRange.strictBound assumeEq) _)
  have h : Proof (lower d x :: Δ) (lower d x) := assumeEq
  refine casesOf (Internal.compare x d) ?_ (previous (PairRange.strictBound assumeEq) _)
  have l : Proof (lower x d :: lower d x :: Δ) (lower x d) := assumeEq
  have e := mapTwo .nodeCode (.refl .zero) (bothSubZero (small (PRA.under _ h)) (small l))
  exact move .expr e.symmEq (.refl d) (reference d (PRA.under _ (PRA.under _ ok)))

end TimeTravelZF.Arithmetic.Certificate.Exchange
