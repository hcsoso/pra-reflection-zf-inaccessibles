import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectAtoms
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

include E
def tagRow (j : Nat) (hj : j = 8 ∨ j = 10 ∨ j = 11) (d k : Term n)
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (p : Row Δ w g (result m (if j = 10 then .unary .succ d else d) k a b)) :
    Row Δ w g (result m d k (SeedDenotation.tag j a) (SeedDenotation.tag j b)) := by
  let v := five m (target d) (target k) a b
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases ha (Fin.cases hb (fun i => Fin.elim0 i)))))
  let u : Term 5 := if j = 10 then .unary .succ (.var 1) else .var 1
  let I := rule (.var 0) u (.var 2) (.var 3) (.var 4)
  have law : Proof [] (.imp I (rule (.var 0) (.var 1) (.var 2) (tagTerm j (.var 3)) (tagTerm j (.var 4)))) := by
    by_cases h : j = 8
    · subst j; exact .impIntro (at8 (.logical (.premise .zero)))
    by_cases l : j = 10
    · subst j; exact .impIntro (at10 (.logical (.premise .zero)))
    have e : j = 11 := by omega
    subst j
    exact .impIntro (at11 (.logical (.premise .zero)))
  have l : Row Δ w g (Pattern.form (direct v) I) := by
    unfold I
    rw [← composed]
    by_cases h : j = 10
    · rw [ite_eq_left h] at p
      simp only [u,ite_eq_left h]
      exact p.cast (shift (.refl _) (Carry.numberSucc d) (.refl _) (.refl _) (.refl _))
    · rw [ite_eq_right h] at p
      simp only [u,ite_eq_right h]
      exact p
  let r := via E.ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv E.ctx) law) l
  rw [← composed] at r
  exact cast (liftOne j v (.var 3)) (liftOne j v (.var 4)) r

def joinRow (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hx : Proof Δ (expression w x)) (hy : Proof Δ (expression w y))
    (p : Row Δ w g (result m d k a b)) (q : Row Δ w g (result m d k x y)) :
    Row Δ w g (result m d k (SeedDenotation.tag 9 (SeedDenotation.pair a x))
      (SeedDenotation.tag 9 (SeedDenotation.pair b y))) := by
  let v := seven m (target d) (target k) a b x y
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases (numeralOk _ _) (Fin.cases ha (Fin.cases hb (Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)))))))
  let I := rule (.var (n := 7) 0) (.var 1) (.var 2) (.var 3) (.var 4)
  let J := rule (.var (n := 7) 0) (.var 1) (.var 2) (.var 5) (.var 6)
  have law : Proof [] (.imp I (.imp J (rule (.var 0) (.var 1) (.var 2)
      (joinCode 9 (.var 3) (.var 5)) (joinCode 9 (.var 4) (.var 6))))) :=
    .impIntro (.impIntro (at9 (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have l : Row Δ w g (Pattern.form (direct v) I) := by
    unfold I
    rw [← composed]
    exact p
  have r : Row Δ w g (Pattern.form (direct v) J) := by
    unfold J
    rw [← composed]
    exact q
  let h := liftTwo E.ctx ok law l r
  rw [← composed] at h
  exact cast (liftPair 9 v (.var 3) (.var 5)) (liftPair 9 v (.var 4) (.var 6)) h

def output (x i : Term n) := Pattern.expr (slots x i) (Inst.result (.var 0) (.var 1))

def finishRow (ha : Proof Δ (expression w a)) (p : Row Δ w g (result m .zero k m a)) :
    Row Δ w g (equals (output m (target k)) a) := by
  let v := Scan.inputs m (target k) a
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases E.ok (Fin.cases (numeralOk _ _)
    (Fin.cases ha (fun i => Fin.elim0 i)))
  let I := rule (.var (n := 3) 0) .zero (.var 1) (.var 0) (.var 2)
  have law : Proof [] (.imp I (.eq (Inst.result (.var 0) (.var 1)) (.var 2))) :=
    .impIntro (finish (.logical (.premise .zero)))
  have l : Row Δ w g (Pattern.form (direct v) I) := by
    unfold I
    rw [← composed]
    exact p.cast (shift (.refl _) (Quote.quoteZero (xs := v)) (.refl _) (.refl _) (.refl _))
  exact via E.ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv E.ctx) law) l

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
