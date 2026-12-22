import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectRoom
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

def bump (d k x : Term n) := Term.ternary .ifZero (.binary .sub d x) (.binary .add x k) x

def bumpIn (k : Term n) (h : Proof Δ (Internal.lower d (.unary .succ x))) :
    Proof Δ (.eq (bump d k x) x) :=
  (mapThree .ifZero (posDiff h) (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def bumpOut (k : Term n) (h : Proof Δ (Internal.lower x d)) :
    Proof Δ (.eq (bump d k x) (.binary .add x k)) :=
  (mapThree .ifZero ((mapTwo .sub (.refl d) h.symmEq).eqTrans (subBound _ _))
    (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def shifted (h : Proof Δ (Walk.here (.param RenameCode.step k) x d f a)) :
    Proof Δ (.eq (.app (RenameCode.shift f) (env x d k)) (bump d k a)) := by
  let v := env x d k
  have l := Walk.lift h
  have r := Walk.lift (Walk.depth (Δ := Δ) (.param RenameCode.step k) x d)
  exact ternaryComp .ifZero _ _ _ v (binaryComp .sub _ _ v r l)
    (binaryComp .add _ _ v l (.equation (.proj 2 v))) l

def left (j x y d k : Term n) :
    Proof Δ (.eq (.app (RenameCode.shift Target.l) (env (split j x y) d k)) (bump d k x)) :=
  shifted ((unaryComp .leftCode _ _ (MP.right (Walk.source _ _ _))).eqTrans (pairFields.left x y))
def right (j x y d k : Term n) :
    Proof Δ (.eq (.app (RenameCode.shift Target.r) (env (split j x y) d k)) (bump d k y)) :=
  shifted ((unaryComp .rightCode _ _ (MP.right (Walk.source _ _ _))).eqTrans (pairFields.right x y))
def raw (j x d k : Term n) :
    Proof Δ (.eq (.app (RenameCode.shift Target.raw) (env (cons j x) d k)) (bump d k x)) :=
  shifted (MP.right (Walk.source _ _ _))

def step0 (x y d k : Term n) :
    Proof Δ (.eq (rn (split (.numeral 0) x y) d k)
      (split (.numeral 0) (bump d k x) (bump d k y))) :=
  (Arity.Rename.step0 _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (binaryComp .pairCode _ _ _
    (left _ _ _ _ _) (right _ _ _ _ _)))
def step1 (x y d k : Term n) :
    Proof Δ (.eq (rn (split (.numeral 1) x y) d k)
      (split (.numeral 1) (bump d k x) (bump d k y))) :=
  (Arity.Rename.step1 _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (binaryComp .pairCode _ _ _
    (left _ _ _ _ _) (right _ _ _ _ _)))
def step2 (x y d k : Term n) :
    Proof Δ (.eq (rn (split (.numeral 2) x y) d k)
      (split (.numeral 2) (bump d k x) (bump d k y))) :=
  (Arity.Rename.step2 _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (binaryComp .pairCode _ _ _
    (left _ _ _ _ _) (right _ _ _ _ _)))
def step3 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 3) x) d k) (cons (.numeral 3) (bump d k x))) :=
  (Arity.Rename.step3 _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (raw _ _ _ _))
def step4 (x d k : Term n) :
    Proof Δ (.eq (rn (cons (.numeral 4) x) d k) (cons (.numeral 4) (bump d k x))) :=
  (Arity.Rename.step4 _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (raw _ _ _ _))
def step5 (x y d k : Term n) :
    Proof Δ (.eq (rn (split (.numeral 5) x y) d k) (split (.numeral 5) x (bump d k y))) :=
  (Arity.Rename.step5 _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (.refl _) (right _ _ _ _ _)))
end Shifts

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
