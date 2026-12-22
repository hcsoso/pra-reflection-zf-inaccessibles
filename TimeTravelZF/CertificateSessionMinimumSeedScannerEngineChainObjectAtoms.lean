import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectLifting
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenBinder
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

namespace Instantiate
open Arity.Rename (rn)
open Walk (Mode)
variable {k h u i j : Term n} {f : Program 2}

open TreeScan
open Parameter.ScanTable.LaunchCode.ForEngine.Outer.Elevate (room enough small tagMap joinMap)
open Rename.Target (entry)
variable {c r t l g : Term n}

open Template (Row)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked.AllowanceRead (target)
open SeedDenotation (tag)
open RootCut (four)
open ClaimCode.Path.ArithmeticRead.Traverse (five)
open Links (via liftTwo)
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
attribute [local irreducible] Arithmetic.Certificate.program
set_option maxHeartbeats 450000
variable {o e : Term n}

open NumericOnly (tagEq)
open Arity.TwoLevels (seven)
open ObjectRoom.Instantiate
variable (E : Env Δ w g m)

def result (m d k x y : Term n) := value m (target d) (target k) x y

def cast (e : Proof Δ (.eq x a)) (f : Proof Δ (.eq y b)) (h : Row Δ w g (result m d k a b)) :
    Row Δ w g (result m d k x y) := h.cast (shift (.refl _) (.refl _) (.refl _) e.symmEq f.symmEq)
include E
def pairRow (j : Nat) (lt : j < 3) (d k x y : Term n) :
    Row Δ w g (result m d k (SeedDenotation.tag j (SeedDenotation.pair (before d k x) (before d k y)))
      (SeedDenotation.tag j (SeedDenotation.pair (after d k x) (after d k y)))) := by
  let v := seven m (target d) (target k) (before d k x) (after d k x) (before d k y) (after d k y)
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _)
      (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i)))))))
  let I := loc (.var (n := 7) 1) (.var 2) (.var 3) (.var 4)
  let J := loc (.var (n := 7) 1) (.var 2) (.var 5) (.var 6)
  let A := joinCode j (.var (n := 7) 3) (.var 5)
  let B := joinCode j (.var (n := 7) 4) (.var 6)
  have law : Proof [] (.imp I (.imp J (rule (.var 0) (.var 1) (.var 2) A B))) :=
    .impIntro (.impIntro (atPair j lt _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have l : Row Δ w g (Pattern.form (direct v) I) := by
    unfold I
    rw [← indexEq]
    exact indexAt E.ctx _ _ _
  have r : Row Δ w g (Pattern.form (direct v) J) := by
    unfold J
    rw [← indexEq]
    exact indexAt E.ctx _ _ _
  let a := liftTwo E.ctx ok law l r
  rw [← composed] at a
  exact cast (liftPair j v (.var 3) (.var 5)) (liftPair j v (.var 4) (.var 6)) a

def oneRow (j : Nat) (hj : j = 3 ∨ j = 4) (d k x : Term n) :
    Row Δ w g (result m d k (SeedDenotation.tag j (before d k x)) (SeedDenotation.tag j (after d k x))) := by
  let v := five m (target d) (target k) (before d k x) (after d k x)
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i)))))
  let I := loc (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  have law : Proof [] (.imp I (rule (.var 0) (.var 1) (.var 2) (tagTerm j (.var 3)) (tagTerm j (.var 4)))) := by
    by_cases h : j = 3
    · subst j; exact .impIntro (atRoof _ (.logical (.premise .zero)))
    · have e : j = 4 := hj.resolve_left h
      subst j
      exact .impIntro (atBank _ (.logical (.premise .zero)))
  have l : Row Δ w g (Pattern.form (direct v) I) := by
    unfold I
    rw [← indexEq]
    exact indexAt E.ctx _ _ _
  let a := via E.ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv E.ctx) law) l
  rw [← composed] at a
  exact cast (liftOne j v (.var 3)) (liftOne j v (.var 4)) a

def fiveRow (d k x : Term n) (h : Proof Δ (expression w a)) :
    Row Δ w g (result m d k (SeedDenotation.tag 5 (SeedDenotation.pair a (before d k x)))
      (SeedDenotation.tag 5 (SeedDenotation.pair a (after d k x)))) := by
  let v := SeedDescent.DepthFold.six m (target d) (target k) a (before d k x) (after d k x)
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases h (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i))))))
  let I := loc (.var (n := 6) 1) (.var 2) (.var 4) (.var 5)
  have law : Proof [] (.imp I (rule (.var 0) (.var 1) (.var 2)
      (joinCode 5 (.var 3) (.var 4)) (joinCode 5 (.var 3) (.var 5)))) :=
    .impIntro (atRow _ _ (.logical (.premise .zero)))
  have l : Row Δ w g (Pattern.form (direct v) I) := by
    unfold I
    rw [← indexEq]
    exact indexAt E.ctx _ _ _
  let r := via E.ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv E.ctx) law) l
  rw [← composed] at r
  exact cast (liftPair 5 v (.var 3) (.var 4)) (liftPair 5 v (.var 3) (.var 5)) r

def relRow (j : Nat) (hj : j = 6 ∨ j = 7) (d k : Term n) (h : Proof Δ (expression w a)) :
    Row Δ w g (result m d k (SeedDenotation.tag j a) (SeedDenotation.tag j a)) := by
  let v := four m (target d) (target k) a
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases h (fun i => Fin.elim0 i))))
  have law : Proof (n := 4) [] (rule (.var 0) (.var 1) (.var 2) (tagTerm j (.var 3)) (tagTerm j (.var 3))) := by
    by_cases e : j = 6
    · subst j; exact atEq _ _ _ _
    · have e : j = 7 := hj.resolve_left e
      subst j
      exact atLt _ _ _ _
  let r := Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv E.ctx) law
  rw [← composed] at r
  exact cast (liftOne j v (.var 3)) (liftOne j v (.var 3)) r

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
