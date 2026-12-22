import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainStatus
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

open NumberSaved.Action (Reads retarget change project projectLink finishRead)

open Fabric.Step (data pack)
open Fabric.Step.Fold (same)
variable {P Q R : Triple n} {gt : 3 < M} {lt : 4 < M}
namespace Channels

open Dynamic.Session.PhysicalLaunch.Switch.Six (subCode)
open Fabric.Step.AuxFold renaming args → leafArgs
open Fabric.Step.Fold (unpack)
open Bounds (inTerm)
variable {z₀ : Term n}

open Fabric.Step (Space algebra)
open Fabric.Step.AuxFold (Leaves machine result reduce branchAt branchEq executeEq feedEq)
open Fabric.Step.Fold (trans liftEq)
open SeedDescent.DepthFold (tailAt unaryAt binderAt leftAt rightAt)
variable {L : HistoryInduction.Language}

open Arity.Instance (tr step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11)
namespace Plan
variable (c : Plan k M)

open Report (ready)
open Terms (args extend vars)
open Arity.Script (Cell item guard)
variable {j₁ : Fin 12}

def cells (j : Fin 12) : Cell c.check j := by
  match j with
  | ⟨0,_⟩ => exact c.buildCell 0 (c.atPair (c.frame 0) 0 (by decide) _ _ _ (step0 _ _))
  | ⟨1,_⟩ => exact c.buildCell 1 (c.atPair (c.frame 1) 1 (by decide) _ _ _ (step1 _ _))
  | ⟨2,_⟩ => exact c.buildCell 2 (c.atPair (c.frame 2) 2 (by decide) _ _ _ (step2 _ _))
  | ⟨3,_⟩ => exact c.buildCell 3 (c.atSingle (c.frame 3) 3 (by decide) _ _ (step3 _))
  | ⟨4,_⟩ => exact c.buildCell 4 (c.atSingle (c.frame 4) 4 (by decide) _ _ (step4 _))
  | ⟨5,_⟩ => exact c.buildCell 5 (c.at5 (c.frame 5)
      (Bounds.transport (Arity.row _ _) (c.bound 5)) _)
  | ⟨6,_⟩ =>
    have h := Bounds.splitAt (Arity.pair6 _ _) (c.bound 6)
    exact c.buildCell 6 (c.atRel 6 (by decide) (c.frame 6) h.conjLeft h.conjRight (step6 _ _))
  | ⟨7,_⟩ =>
    have h := Bounds.splitAt (Arity.pair7 _ _) (c.bound 7)
    exact c.buildCell 7 (c.atRel 7 (by decide) (c.frame 7) h.conjLeft h.conjRight (step7 _ _))
  | ⟨8,_⟩ => exact c.buildCell 8 (c.at8 (c.frame 8)
      (c.pass (a := .var 2) (d := .var 1) (p₀ := .var 4) (c.side 8).conjRight (c.env 8)))
  | ⟨9,_⟩ =>
    have h : Proof (c.scope 9) (.conj (c.check.accepts (.var 0) (.var 1) (.var 2) (.var 4))
        (c.check.accepts (.var 0) (.var 1) (.var 3) (.var 5))) := (c.side 9).conjRight
    exact c.buildCell 9 (c.at9 (c.frame 9) (c.pass h.conjLeft (c.env 9)) (c.pass h.conjRight (c.env 9)))
  | ⟨10,_⟩ => exact c.buildCell 10 (c.at10 (c.frame 10)
      (c.pass (a := .var 2) (d := .var 1) (p₀ := .var 4) (c.side 10).conjRight (c.env 10)))
  | ⟨11,_⟩ => exact c.buildCell 11 (c.at11 (c.frame 11)
      (c.pass (a := .var 2) (d := .unary .succ (.var 1)) (p₀ := .var 4) (c.side 11).conjRight (c.env 11)))
  | ⟨_+12,h⟩ => omega

def script : Arity.Script.Plan c.check := ⟨c.cells⟩

def read (h : Frame Δ w g x u e l) (ok : Proof Δ (Arity.valid (Descent.room (.binary .sub u l) d) a)) :
    c.Output Δ w g x u l d a := by
  let v := Report.inputs h
  let m := Vector.pack v
  have same := Vector.unpack (Δ := Δ) v
  have eq : Proof Δ (.eq (fst m) (.binary .sub u l)) := same 0
  have valid : Proof Δ (Arity.valid (SeedDescent.room m d) a) :=
    Arity.widen (mapTwo .add eq.symmEq (.refl _)) ok
  have accepted := c.script.prove valid
  rw [checkEq] at accepted
  exact c.decode (c.transport same (accepted.impElim (Report.load h)))

def dynamic := Fabric.Step.AuxFold.generator c.space c.gt c.L c.leaves

def source (h : Frame Δ w g x u e l) :
    Draw Δ w g x (Fabric.Step.Fold.source c.dynamic u e l)
      (translate (.unary .succ l) (MenuFormula.schema u e l) .one)
      (translate l (MenuFormula.schema u e l) .zero) := by
  have ok := ((Arity.closeAll u l _).impElim (Arity.base h.adm)).impElim (withinPrev h.hi)
  let v := c.read (d := .zero) h (Arity.widen (addZero _).symmEq ok)
  let eq := Fabric.Step.AuxFold.codes c.space c.gt c.L c.leaves (m := u) (x := e) (u := l) v.valid
  exact Draw.cast v (Fabric.Step.Fold.flip eq) (.refl _) (.refl _)
end Plan
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
