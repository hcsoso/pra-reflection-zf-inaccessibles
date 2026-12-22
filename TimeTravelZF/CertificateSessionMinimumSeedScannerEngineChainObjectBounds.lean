import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectShift
import TimeTravelZF.CertificateInstanceRaise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open Bounds (combine val field leftField rightField rowStep branch oneChild twoChildren combined fstAt sndAt)

namespace Shifts
open Arity.Rename (rn env)
open Walk (Mode)
variable {k h u i j : Term n} {f : Program 2}

open SeedDescent (room)
open TreeScan.Travel.Inputs (Test.code Test.correct)
open Arity.Rename (step6 step7 step8 step9 step10 step11)
def cap (m d : Term n) := Term.binary .add (room m d) (snd m)
def lock (b : Bool) (m : Term n) := Formula.eq (if b then fst m else snd m) .zero
def unchanged (m _d a b : Term n) :=
  Formula.conj (.imp (lock true m) (.eq a b)) (.imp (lock false m) (.eq a b))
def law (m d x : Term n) := Formula.conj (valid (cap m d) (rn x d (snd m))) (unchanged m d (rn x d (snd m)) x)
def test := law (.var (n := 3) 0) (.var 1) (.var 2)
def spec : SeedDescent.Spec := ⟨ObjectRoom.code,TreeScan.Travel.Inputs.Test.code test⟩
theorem plain : QuantifierFree test :=
  .conj (.imp (.eq _ _) .falsum) (.conj (.imp (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _)))
theorem subLaw (m d x : Term n) : test.subst (Scan.inputs m d x) = law m d x := by
  simp only [test,law,valid,cap,room,unchanged,lock,Bounds.valid,fitsWidth,scopeValue,nonzeroTerm,Formula.neg,
    fst,snd,rn,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.subst_zero,Term.subst_one,apply_ite (Term.subst _),Term.subst]
  rfl
def give (h : Proof Δ (law m d x)) : Proof Δ (spec.output m d x) := by
  rw [← subLaw] at h
  exact (Test.correct (Scan.inputs m d x) plain).give h
def read (h : Proof Δ (spec.output m d x)) : Proof Δ (law m d x) := by
  rw [← subLaw]
  exact (Test.correct (Scan.inputs m d x) plain).take h

def preserve (h : Proof Δ (law m d x)) (b : Bool) :
    Proof Δ (.imp (lock b m) (.eq (rn x d (snd m)) x)) := by
  cases b
  · exact h.conjRight.conjRight
  · exact h.conjRight.conjLeft

def write (e : Proof Δ (.eq (rn x d (snd m)) a)) (v : Proof Δ (valid (cap m d) a))
    (same : ∀ b, Proof (lock b m :: Δ) (.eq a x)) : Proof Δ (spec.output m d x) :=
  give (.conjIntro (move e v) (.conjIntro
    (.impIntro ((PRA.under _ e).eqTrans (same true))) (.impIntro ((PRA.under _ e).eqTrans (same false)))))

def bumped (h : Proof Δ (Internal.lower (room m d) (.unary .succ x))) :
    Proof Δ (Internal.lower (cap m d) (.unary .succ (bump d (snd m) x))) := by
  refine casesOf (zeroCases (.binary .sub d x)) ?_ ?_
  · have eq := bumpOut (snd m) (TreeScan.withinFromSub (x := x) (y := d)
      (Δ := .eq (.binary .sub d x) .zero :: Δ) assumeEq)
    exact replaceBound (.refl _) (mapOne .succ eq.symmEq) (WidthScan.addRight _ (PRA.under _ h))
  · let z := Term.binary .sub d x
    let H := Formula.eq z (.unary .succ (.unary .pred z))
    have q : Proof (H :: Δ) H := assumeEq
    have eq := (mapThree .ifZero q (.refl (.binary .add x (snd m))) (.refl x)).eqTrans (succBranch _ _ _)
    exact replaceBound (.refl _) (mapOne .succ eq.symmEq) (extendBound (TreeScan.fitOfGap (.refl _)) (PRA.under _ h))

def fixed (h : Proof Δ (Internal.lower (room m d) (.unary .succ x))) (b : Bool) :
    Proof (lock b m :: Δ) (.eq (bump d (snd m) x) x) := by
  cases b
  · have e : Proof (lock false m :: Δ) (.eq (snd m) .zero) := assumeEq
    have a := (mapTwo .add (.refl x) e).eqTrans (addZero _)
    refine casesOf (zeroCases (.binary .sub d x)) ?_ ?_
    · exact (mapThree .ifZero assumeEq (PRA.under _ a) (.refl x)).eqTrans (zeroBranch _ _)
    · exact (mapThree .ifZero assumeEq (PRA.under _ a) (.refl x)).eqTrans (succBranch _ _ _)
  · have e : Proof (lock true m :: Δ) (.eq (fst m) .zero) := assumeEq
    exact bumpIn _ (replaceBound ((mapTwo .add e (.refl _)).eqTrans (zeroAdd _)) (.refl _) (PRA.under _ h))

def atPair (j : Nat) (ok : Proof Δ (valid (room m d) (split (.numeral j) x y)))
    (shape : ∀ a b : Term n, Proof Δ (.eq (count (split (.numeral j) a b)) (joinValue (slot a) (slot b))))
    (e : Proof Δ (.eq (rn (split (.numeral j) x y) d (snd m))
      (split (.numeral j) (bump d (snd m) x) (bump d (snd m) y)))) :
    Proof Δ (spec.output m d (split (.numeral j) x y)) := by
  let v := TreeScan.splitBound (Bounds.transport (shape x y) ok)
  let l := bound v.conjLeft
  let r := bound v.conjRight
  exact write e (pairAt (shape _ _) (bumped l) (bumped r)) (fun b =>
    mapTwo .nodeCode (.refl _) (mapTwo .pairCode (fixed l b) (fixed r b)))

def atOne (j : Nat) (ok : Proof Δ (valid (room m d) (cons (.numeral j) x)))
    (shape : ∀ a : Term n, Proof Δ (.eq (count (cons (.numeral j) a)) (slot a)))
    (e : Proof Δ (.eq (rn (cons (.numeral j) x) d (snd m)) (cons (.numeral j) (bump d (snd m) x)))) :
    Proof Δ (spec.output m d (cons (.numeral j) x)) := by
  let l := bound (Bounds.transport (shape x) ok)
  exact write e (Bounds.transport (shape _).symmEq (locate (bumped l)))
    (fun b => mapTwo .nodeCode (.refl _) (fixed l b))
end Shifts

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
