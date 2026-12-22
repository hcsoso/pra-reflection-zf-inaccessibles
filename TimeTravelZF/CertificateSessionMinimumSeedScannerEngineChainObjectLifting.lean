import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectLaw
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

def value (m d k x y : Term n) :=
  Pattern.form (direct (five m d k x y)) (rule (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def shift (em : Proof Δ (.eq m a)) (ed : Proof Δ (.eq d b)) (ek : Proof Δ (.eq k c))
    (ex : Proof Δ (.eq x p)) (ey : Proof Δ (.eq y q)) :
    Proof Δ (.eq (value m d k x y) (value a b c p q)) :=
  Carry.formMove (v := five m d k x y) (z := five a b c p q)
    (Fin.cases em (Fin.cases ed (Fin.cases ek (Fin.cases ex (Fin.cases ey (fun i => Fin.elim0 i)))))) _

theorem fivePlug {s : Nat} (v : Fin s → Term n) (a b c x y : Term s) (t : Term 5) :
    Pattern.expr (five (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v c)
      (Pattern.expr v x) (Pattern.expr v y)) t =
      Pattern.expr v (t.subst (five a b c x y)) := by
  rw [plugged]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))))) i <;> rfl

theorem composed {s : Nat} (v : Fin s → Term n) (a b c x y : Term s) :
    value (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v c) (Pattern.expr v x) (Pattern.expr v y) =
      Pattern.form (direct v) (rule a b c x y) := by
  unfold value rule
  simp only [Internal.lower,room,Rename.Target.entry,TreeScan.Rename.key,TreeScan.Travel.pair,
    Pattern.form,ClaimCode.Path.ArithmeticRead.direct,fivePlug,Term.subst_binary]
  rfl

def index (v : Fin 4 → Term n) := Pattern.form (direct v) (loc (.var 0) (.var 1) (.var 2) (.var 3))
theorem indexEq {s : Nat} (v : Fin s → Term n) (a b c x : Term s) :
    index (four (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v c) (Pattern.expr v x)) =
      Pattern.form (direct v) (loc a b c x) := by
  unfold index loc
  simp only [Shifts.act,Pattern.form,ClaimCode.Path.ArithmeticRead.direct,Links.onFour,Term.subst_ternary]
  rfl

def before (d k x : Term n) := target (Shifts.bump (.unary .succ d) (.unary .succ k) x)
def after (d k x : Term n) := target (Shifts.bump d k x)
def indexAt (env : Proof Δ (envOk w g)) (d k x : Term n) :
    Row Δ w g (index (four (target d) (target k) (before d k x) (after d k x))) := by
  let v := four d k (Shifts.bump (.unary .succ d) (.unary .succ k) x) (Shifts.bump d k x)
  let p := Quote.Embed.Arg.evaluate env v (Shifts.act (.var 0) (.var 1) (.var 2))
  have e := Shifts.cancel (Δ := Δ) d k x
  simp only [Shifts.act,Term.subst_ternary] at p
  exact (Quote.cast p (.refl _) (mapOne Target.numerals e)).row

def tagMove (j : Nat) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (SeedDenotation.tag j x) (SeedDenotation.tag j y)) :=
  Numerics.Eval.binMove .nodeCode (.refl _) e

def liftOne (j : Nat) {s : Nat} (v : Fin s → Term n) (x : Term s) :
    Proof Δ (.eq (SeedDenotation.tag j (Pattern.expr v x)) (Pattern.expr v (tagTerm j x))) :=
  NumericOnly.tagEq j v x
def liftPair (j : Nat) {s : Nat} (v : Fin s → Term n) (x y : Term s) :
    Proof Δ (.eq (SeedDenotation.tag j (SeedDenotation.pair (Pattern.expr v x) (Pattern.expr v y)))
      (Pattern.expr v (joinCode j x y))) :=
  NumericOnly.tagEq j v (.binary .pairCode x y)

structure Env (Δ : List (Formula n)) (w g m : Term n) where
  ctx : Proof Δ (envOk w g)
  ok : Proof Δ (expression w m)

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
