import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationNumeric
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainReport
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
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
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
variable {D N I F : Term 2}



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
namespace Terms
open Report (ready both frame)
variable {lt : 4 < M}

def params (v : Fin 9 → Term n) := Travel.pair (v 4) (v 6)
def symbols (lt : 4 < M) (v : Fin 9 → Term n) (d a : Term n) := Paired.result lt (params v) d a
def status (lt : 4 < M) (v : Fin 9 → Term n) (d a p : Term n) :=
  both (v 1) (v 2) (v 3) (symbols lt v d a) (translated (.unary .succ (v 6)) (.unary .succ d) a)
    (translated (v 6) d a) p

theorem subStatus (σ : Fin n → Term m) :
    (status lt v₀ d a p₀).subst σ =
      status lt (fun i => (v₀ i).subst σ) (d.subst σ) (a.subst σ) (p₀.subst σ) := by
  simp only [status,Report.sub,symbols,Paired.result,params,Travel.pair,runSub,translated,
    ClaimCode.Path.raised,SeedDenotation.arithmetic,Term.subst_binary,Term.subst_unary]

def check (lt : 4 < M) : Check where
  formula := .imp (ready (Vector.read (.var 0) 9))
    (status lt (Vector.read (.var 0) 9) (.var 1) (.var 2) (.var 3))
  plain := .imp (Report.readyPlain _) (Report.plain ..)

def args (z : Term n) := Vector.read z 9

theorem checkEq (lt : 4 < M) (z d a p : Term n) :
    (check lt).accepts z d a p = Formula.imp (ready (args z)) (status lt (args z) d a p) := by
  simp only [Check.accepts,check,Formula.subst,Report.subReady,subStatus,Vector.subRead]
  rfl

def pass (h : Proof Δ ((check lt).accepts z d a p₀)) (r : Proof Δ (ready (args z))) :
    Values Δ (args z 1) (args z 2) (args z 3) (symbols lt (args z) d a) (args z 6) d a := by
  rw [checkEq] at h
  exact Report.read (h.impElim r)

def send (h : Values Δ (v₀ 1) (v₀ 2) (v₀ 3) (symbols lt v₀ d a) (v₀ 6) d a) :
    Proof Δ (status lt v₀ d a (Report.code h)) := Report.write h

def varEq (lt : 4 < M) (μ d a : Term n) :
    Proof Δ (.eq (Paired.result lt μ d (cons .zero a)) (variableAt M μ d a)) := by
  have h := Fabric.Step.AuxFold.Numeric.variableAt (Δ := Δ) lt μ d a
  simp only [Paired.plan,renameVar] at h
  exact h

def zeroEq (lt : 4 < M) (μ d : Term n) (_h : Proof Δ (.eq a .zero)) :
    Proof Δ (.eq (Paired.result lt μ d (cons .one a)) (Paired.blank M)) := by
  have q := Fabric.Step.AuxFold.Numeric.literal (Δ := Δ) lt μ d a
  simp only [Paired.plan,renameBlank] at q
  exact q

def incEq (lt : 4 < M) (μ d a : Term n) :
    Proof Δ (.eq (Paired.result lt μ d (cons (.numeral 2) a))
      (Paired.next (Nat.lt_trans (by decide : 3 < 4) lt) (Paired.result lt μ d a))) := by
  have h := Fabric.Step.AuxFold.Numeric.successor (Δ := Δ) lt μ d a
  simp only [Paired.plan,renameNext] at h
  exact h

def binEq (lt : 4 < M) (μ d a b : Term n) (mul : Bool) :
    Proof Δ (.eq (Paired.result lt μ d (split (.numeral (Library.Partial.key mul)) a b))
      (Paired.both lt mul (Paired.result lt μ d a) (Paired.result lt μ d b))) := by
  cases mul
  · have h := Fabric.Step.AuxFold.Numeric.plus (Δ := Δ) lt μ d a b
    simp only [Paired.plan,renameBoth] at h
    exact h
  · have h := Fabric.Step.AuxFold.Numeric.times (Δ := Δ) lt μ d a b
    simp only [Paired.plan,renameBoth] at h
    exact h

def Result (lt : 4 < M) (v : Fin 9 → Term n) (d a : Term n) (Δ : List (Formula n)) :=
  Values Δ (v 1) (v 2) (v 3) (symbols lt v d a) (v 6) d a

def var (lt : 4 < M) (v : Fin 9 → Term n)
    (h : Values Δ (v 1) (v 2) (v 3) (variableAt M (params v) d a) (v 6) d (cons .zero a)) :
    Result lt v d (cons .zero a) Δ :=
  Duo.cast h (varEq lt _ _ _).symmEq (.refl _) (.refl _)

def literal (lt : 4 < M) (d : Term n) (h : Proof Δ (ready v₀)) (e : Proof Δ (.eq a .zero)) :
    Result lt v₀ d (cons .one a) Δ := by
  let f := Report.frame h
  let b := empty f.ctx f.hx lt (v₀ 6) d
  have c := mapTwo .nodeCode (.refl .one) e.symmEq
  exact Duo.cast b (zeroEq lt _ _ e).symmEq
    (mapTwo Substitution.raise (.refl _) (mapTwo DenialCode.termP c (.refl _)))
    (mapTwo Substitution.raise (.refl _) (mapTwo DenialCode.termP c (.refl _)))

def succ (h : Proof Δ (ready v₀)) (l : Result lt v₀ d a Δ) :
    Result lt v₀ d (cons (.numeral 2) a) Δ :=
  Duo.cast (nextValue (Report.frame h).ctx (Report.frame h).hx lt l) (incEq lt _ _ _).symmEq (.refl _) (.refl _)

def binary (mul : Bool) (h : Proof Δ (ready v₀)) (l : Result lt v₀ d a Δ) (r : Result lt v₀ d b Δ) :
    Result lt v₀ d (split (.numeral (Library.Partial.key mul)) a b) Δ :=
  Duo.cast (twoValues (Report.frame h).ctx (Report.frame h).hx lt l r mul) (binEq lt _ _ _ _ mul).symmEq (.refl _) (.refl _)
end Terms
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
