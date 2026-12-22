import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWideLogic
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialLaw
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
namespace Eval
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {N I F : Term 2}



variable {w c e f τ l : Term n}

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}

open ClaimCode.Path (raised raiseApp raiseRef vectorCons vectorNil appMove)
open NumberSaved.Action (bin uni raiseBin)
open SeedDenotation (tag arithmetic pair)
open SourceProgram.Checked.AllowanceRead (target)
open Fabric.Agree
open Translation (split)
variable {o j₀ k₀ : Term n}
attribute [local irreducible] Arithmetic.Certificate.program

open Template (pairMove)
open SourceProgram.Checked (AllowanceRead.call)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {m₀ : Nat} {t r₀ : Term 1} {ρ : Fin 1 → Term n}

variable {M : Nat}
open NumberSaved.Action (diag)
open SeedDenotation (boundVar localEq freeEq)

open TreeScan.Travel (fst snd)
open NumberSaved.Action (emit readBack total)
open ChainCode (translate)
variable {μ : Term n}

open Fabric (Triple firstOut secondOut second)
open DynamicSite (model)
variable {p₀ q₀ a₀ b₀ c₀ f₀ y₀ z₀ : Term n}

open Paired.Tape (selectZero selectSucc)
open Paired (variableAt port constant nearSite hitSite farSite savedProgram)

open SeedDescent.DepthFold (Check Contract Blueprint runSub)
open Paired.Tape (subApp)
open PathFold.Packed (Vector.Equal)
variable {r₁ r₂ : Term n} {v₀ v₁ : Fin 9 → Term n}

open SeedDescent.DepthFold.Contract (clause)

open Paired.Tape (renameVar renameBlank renameNext renameBoth)



namespace Wide
open ObjectWalk.DiagonalRead (ones getMark)
open Links (fits fitsEq moveFits)
open Links.Trace (moveLink ground proveBound)
open ObjectRoom.Instantiate (tagMove liftOne liftPair)
open TreeScan.Travel.Agreement.ObjectWalk (atSlot world)
variable {ι : Term n}

open Arity.TwoLevels (Cell guard accepts)
open Arity.Script (item)
open ObjectRoom (valid)
open Links (subFits)
open SeedDenotation (termProof pairOk)
namespace Plan

def offset (z : Term n) := snd (snd z)
def width (z : Term n) := Descent.room (.unary .succ (fst z)) (offset z)
def ctx (z : Term n) := fst (snd z)
def goal (z d o x : Term n) := fits (translate (offset z) x d) (number o)
def ready (z o x : Term n) := Formula.conj (envOk (width z) (ctx z)) (ObjectRoom.valid o x)
def status (z d o x p : Term n) := Assembly.checked p (width z) (ctx z) (goal z d o x)
def check : Check where
  formula := .imp (ready (.var 0) (Descent.depth (.var 2)) (Descent.source (.var 2)))
    (status (.var 0) (.var 1) (Descent.depth (.var 2)) (Descent.source (.var 2)) (.var 3))
  plain := .imp (.conj (.eq _ _) (.imp (.eq _ _) .falsum)) (.eq _ _)

theorem checkEq (z d o x p : Term n) :
    accepts check z d o x p = Formula.imp (ready z (Descent.depth (WidthScan.key x o)) (Descent.source (WidthScan.key x o)))
      (status z d (Descent.depth (WidthScan.key x o)) (Descent.source (WidthScan.key x o)) p) := by
  simp only [Arity.TwoLevels.accepts,Check.accepts,check,Formula.subst,ready,status,Assembly.checked,seq,cons,width,ctx,offset,
    goal,translate,subFits,ObjectRoom.subValid,Descent.room,Descent.depth,Descent.source,envOk,fst,snd,
    Carry.number,Term.subst_binary,Term.subst_unary,Term.subst_one]
  rfl

def move (eo : Proof Δ (.eq o a)) (ex : Proof Δ (.eq x y)) :
    Proof Δ (.eq (goal z d o x) (goal z d a y)) :=
  moveFits (mapTwo Substitution.raise (.refl _) (mapTwo InstanceCode.formulaP ex (.refl _))) (mapOne Target.numerals eo)

def frame (env : Proof Δ (envOk (width z) (ctx z))) (ok : Proof Δ (ObjectRoom.valid o x)) :
    Proof Δ (ready z (Descent.depth (WidthScan.key x o)) (Descent.source (WidthScan.key x o))) :=
  .conjIntro env (ObjectRoom.widen (WidthScan.extract x o).symmEq (ObjectRoom.move (pairFields.left x _) ok))

def pass (h : Proof Δ (accepts check z d o x r₁)) (env : Proof Δ (envOk (width z) (ctx z)))
    (ok : Proof Δ (ObjectRoom.valid o x)) : Row Δ (width z) (ctx z) (goal z d o x) := by
  rw [checkEq] at h
  exact ⟨_,(h.impElim (frame env ok)).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (move (WidthScan.extract x o) (pairFields.left _ _))))⟩

def Z : Term 7 := .var 0
def D : Term 7 := .var 1
def O : Term 7 := .var 2
def X : Term 7 := .var 3
def Y : Term 7 := .var 4
def K := offset Z
def scope (j : Fin 12) := [ready Z (Descent.depth (WidthScan.key (item j X Y) O))
  (Descent.source (WidthScan.key (item j X Y) O)),guard check j]
def env (j : Fin 12) : Proof (scope j) (envOk (width Z) (ctx Z)) :=
  .conjLeft (.logical (.premise .zero))
def room (j : Fin 12) : Proof (scope j) (ObjectRoom.valid O (item j X Y)) := by
  let a := item j X Y
  have h : Proof (scope j) (ready Z (Descent.depth (WidthScan.key a O)) (Descent.source (WidthScan.key a O))) :=
    .logical (.premise .zero)
  exact ObjectRoom.widen (WidthScan.extract a O) (ObjectRoom.move (pairFields.left a _).symmEq h.conjRight)
def side (j : Fin 12) : Proof (scope j) (guard check j) := .logical (.premise (.succ .zero))
def cell (j : Fin 12) (h : Row (scope j) (width Z) (ctx Z)
    (goal Z D O (item j X Y))) : Cell check j := by
  refine ⟨h.code,?_⟩
  rw [checkEq]
  exact .impIntro (h.check.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (move (WidthScan.extract (item j X Y) O).symmEq (pairFields.left _ _).symmEq))))

def cast (e : Proof Δ (.eq (translate (offset z) x d) y))
    (h : Row Δ (width z) (ctx z) (fits y (number o))) : Row Δ (width z) (ctx z) (goal z d o x) :=
  h.cast (moveFits e.symmEq (.refl _))

def good (ok : Proof Δ (Arity.valid (SeedDescent.room z d) x)) :
    Proof Δ (expression (width z) (translate (offset z) x d)) := Arity.Instance.raised _ _ _ ok
end Plan

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
