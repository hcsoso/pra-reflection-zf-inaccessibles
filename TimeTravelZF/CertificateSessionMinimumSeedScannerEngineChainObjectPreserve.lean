import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectBounds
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

def nodes (m d t x : Term n) : spec.Case m d (cons t x) := by
  refine spec.dispatch 0 t x (spec.unpack 0 x ?_) ?_
  · intro a b Γ _ ok
    exact atPair 0 ok pair0 (step0 _ _ _ _)
  refine spec.dispatch 1 _ x (spec.unpack 1 x ?_) ?_
  · intro a b Γ _ ok
    exact atPair 1 ok pair1 (step1 _ _ _ _)
  refine spec.dispatch 2 _ x (spec.unpack 2 x ?_) ?_
  · intro a b Γ _ ok
    exact atPair 2 ok pair2 (step2 _ _ _ _)
  refine spec.dispatch 3 _ x ?_ ?_
  · intro Γ _ ok
    exact atOne 3 ok one3 (step3 _ _ _)
  refine spec.dispatch 4 _ x ?_ ?_
  · intro Γ _ ok
    exact atOne 4 ok one4 (step4 _ _ _)
  refine spec.dispatch 5 _ x (spec.unpack 5 x ?_) ?_
  · intro a b Γ _ ok
    let l := bound (Bounds.transport (row _ _) ok)
    exact write (step5 _ _ _ _) (Bounds.transport (row _ _).symmEq (locate (bumped l)))
      (fun q => mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (fixed l q)))
  refine spec.dispatch 6 _ x ?_ ?_
  · intro Γ _ _
    exact write (step6 _ _ _) (atom (atom6 _) _) (fun _ => .refl _)
  refine spec.dispatch 7 _ x ?_ ?_
  · intro Γ _ _
    exact write (step7 _ _ _) (atom (atom7 _) _) (fun _ => .refl _)
  refine spec.dispatch 8 _ x ?_ ?_
  · intro Γ h ok
    let p := spec.usePrior h (WidthScan.less d (rightBound _ _))
    let l := read (p.impElim (Bounds.transport (neg _) ok))
    exact write (step8 _ _ _) (Bounds.transport (neg _).symmEq l.conjLeft)
      (fun q => mapTwo .nodeCode (.refl _) ((PRA.under _ (preserve l q)).impElim assumeEq))
  refine spec.dispatch 9 _ x (spec.unpack 9 x ?_) ?_
  · intro a b Γ h ok
    let v := Bounds.splitAt (join _ _) ok
    let p := spec.usePrior h (WidthScan.less d (Translation.lhsLt _ _ _))
    let q := spec.usePrior h (WidthScan.less d (Translation.rhsLt _ _ _))
    let l := read (p.impElim v.conjLeft)
    let r := read (q.impElim v.conjRight)
    exact write (step9 _ _ _ _) (joinValid l.conjLeft r.conjLeft) (fun i =>
      mapTwo .nodeCode (.refl _) (mapTwo .pairCode ((PRA.under _ (preserve l i)).impElim assumeEq)
        ((PRA.under _ (preserve r i)).impElim assumeEq)))
  refine spec.dispatch 10 _ x ?_ ?_
  · intro Γ h ok
    let p := spec.usePrior h (WidthScan.deeper d (rightBound _ _))
    let l := read (p.impElim (widen (addSucc _ _).symmEq (child ok)))
    have e : Proof Γ (.eq (cap m (.unary .succ d)) (.unary .succ (cap m d))) :=
      (mapTwo .add (addSucc _ _) (.refl _)).eqTrans (succAdd _ _)
    exact write (step10 _ _ _) (bind (widen e l.conjLeft))
      (fun q => mapTwo .nodeCode (.refl _) ((PRA.under _ (preserve l q)).impElim assumeEq))
  refine spec.dispatch 11 _ x ?_ ?_
  · intro Γ h ok
    let p := spec.usePrior h (WidthScan.less d (rightBound _ _))
    let l := read (p.impElim (Bounds.transport (num _) ok))
    exact write (step11 _ _ _) (Bounds.transport (num _).symmEq l.conjLeft)
      (fun q => mapTwo .nodeCode (.refl _) ((PRA.under _ (preserve l q)).impElim assumeEq))
  exact spec.impossible (Bounds.overflow rows _ x)

def input (m d k : Term n) : Proof Δ (.eq (room (pair m k) d) (.binary .add m d)) :=
  mapTwo .add (pairFields.left _ _) (.refl _)

def run (k : Term n) (h : Proof Δ (valid (.binary .add m d) x)) : Proof Δ (law (pair m k) d x) :=
  read ((spec.prove (spec.assemble (Bounds.nullEq rows) nodes) _ _ _).impElim
    (widen (input m d k).symmEq h))

def closed (k : Term n) (h : Proof Δ (valid d x)) : Proof Δ (.eq (rn x d k) x) := by
  let v := run k (widen (zeroAdd d).symmEq h)
  exact (mapThree RenameCode.rename (.refl _) (.refl _) (pairFields.right .zero k).symmEq).eqTrans
    (v.conjRight.conjLeft.impElim (pairFields.left _ _))

def zero (h : Proof Δ (valid m x)) : Proof Δ (.eq (rn x .zero .zero) x) := by
  let v := run .zero (widen (addZero m).symmEq h)
  exact (mapThree RenameCode.rename (.refl _) (.refl _) (pairFields.right m .zero).symmEq).eqTrans
    (v.conjRight.conjRight.impElim (pairFields.right _ _))

def scope (k : Term n) (h : Proof Δ (valid m x)) :
    Proof Δ (valid (.binary .add m k) (rn x .zero k)) := by
  let v := run k (widen (addZero m).symmEq h)
  exact move (mapThree RenameCode.rename (.refl _) (.refl _) (pairFields.right m k).symmEq)
    (widen (mapTwo .add ((input _ _ _).eqTrans (addZero _)) (pairFields.right _ _)) v.conjLeft)
end Shifts

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
