import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectLogic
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

open Arity.Instance (tr)
open Arity.TwoLevels (Cell guard accepts)
open SeedDescent.DepthFold (Check)
open Arity.Script (item)
variable {r₀ : Term n}
open PathFold.Packed PRA.Specialize
namespace Plan

def width (z : Term n) := Term.unary .succ (fst z)
def ctx (z : Term n) := fst (snd z)
def fuel (z : Term n) := fst (snd (snd z))
def idx (z : Term n) := snd (snd (snd z))
def left (k d o x : Term n) := tr (rn x (.unary .succ o) (.unary .succ k)) d
def right (k d o x : Term n) := tr (rn x o k) d
def goal (m k d o x : Term n) := result m o k (left k d o x) (right k d o x)
def ready (z : Term n) := Formula.conj (envOk (width z) (ctx z)) (expression (width z) (fuel z))
def status (z d o x p : Term n) :=
  Assembly.checked p (width z) (ctx z) (goal (fuel z) (idx z) d o x)
def check : Check where
  formula := .imp (ready (.var 0))
    (status (.var 0) (.var 1) (Descent.depth (.var 2)) (Descent.source (.var 2)) (.var 3))
  plain := .imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)

theorem subValue {r : Nat} (σ : Fin n → Term r) :
    (value m d k x y).subst σ = value (m.subst σ) (d.subst σ) (k.subst σ) (x.subst σ) (y.subst σ) := by
  rw [value,Rename.plain]
  unfold value
  congr 2
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))))) i <;> rfl

theorem checkEq (z d o x p : Term n) :
    accepts check z d o x p = Formula.imp (ready z)
      (status z d (Descent.depth (WidthScan.key x o)) (Descent.source (WidthScan.key x o)) p) := by
  simp only [accepts,Check.accepts,check,Formula.subst,ready,status,Assembly.checked,seq,cons,width,ctx,fuel,idx,
    goal,result,left,right,tr,rn,subValue,Descent.depth,Descent.source,envOk,expression,fst,snd,
    SourceProgram.Checked.AllowanceRead.target,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one]
  rfl

def move (em : Proof Δ (.eq m a)) (ek : Proof Δ (.eq k b)) (eo : Proof Δ (.eq o c)) (ex : Proof Δ (.eq x y)) :
    Proof Δ (.eq (goal m k d o x) (goal a b d c y)) :=
  shift em (mapOne Target.numerals eo) (mapOne Target.numerals ek)
    (mapTwo InstanceCode.formulaP (mapThree RenameCode.rename ex (mapOne .succ eo) (mapOne .succ ek)) (.refl _))
    (mapTwo InstanceCode.formulaP (mapThree RenameCode.rename ex eo ek) (.refl _))

def issue (h : Proof Δ (status z d o x p)) :
    Proof Δ (status z d (Descent.depth (WidthScan.key x o)) (Descent.source (WidthScan.key x o)) p) :=
  h.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (move (.refl _) (.refl _) (WidthScan.extract x o).symmEq (pairFields.left _ _).symmEq)))

def pass (h : Proof Δ (accepts check z d o x p)) (r : Proof Δ (ready z)) :
    Row Δ (width z) (ctx z) (goal (fuel z) (idx z) d o x) := by
  rw [checkEq] at h
  exact ⟨_,(h.impElim r).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (move (.refl _) (.refl _) (WidthScan.extract x o) (pairFields.left _ _))))⟩

def scope (j : Fin 12) := [ready (.var (n := 7) 0),guard check j]
def env (j : Fin 12) : Proof (scope j) (ready (.var 0)) := .logical (.premise .zero)
def side (j : Fin 12) : Proof (scope j) (guard check j) := .logical (.premise (.succ .zero))
def inputs (j : Fin 12) : Env (scope j) (width (.var 0)) (ctx (.var 0)) (fuel (.var 0)) :=
  ⟨(env j).conjLeft,(env j).conjRight⟩
def cell (j : Fin 12) (h : Row (scope j) (width (.var 0)) (ctx (.var 0))
    (goal (fuel (.var 0)) (idx (.var 0)) (.var 1) (.var 2) (item j (.var 3) (.var 4)))) : Cell check j := by
  refine ⟨h.code,?_⟩
  rw [checkEq]
  exact .impIntro (issue h.check)

def leftOk (k o : Term n) (ok : Proof Δ (Arity.valid (Descent.room w d) x)) :
    Proof Δ (expression (.unary .succ w) (left k d o x)) :=
  Arity.Instance.validAt _ _ (Arity.Rename.preserve _ _ ok)
def rightOk (k o : Term n) (ok : Proof Δ (Arity.valid (Descent.room w d) x)) :
    Proof Δ (expression (.unary .succ w) (right k d o x)) :=
  Arity.Instance.validAt _ _ (Arity.Rename.preserve _ _ ok)
end Plan

end Instantiate
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
