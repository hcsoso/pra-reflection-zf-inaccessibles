import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainOperand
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
structure Plan (k M : Nat) where
  space : Space k M
  gt : 3 < M
  lt : 4 < M
  lim : Slot.termPeak Rule.readOne < M
  L : HistoryInduction.Language
namespace Plan
variable (c : Plan k M)

def leaves := (Paired.terms c.lt).leaves c.gt
def generated (m d a : Term n) := result c.space c.gt c.L c.leaves m d a
def channel (m d a : Term n) := Fabric.Step.data (c.generated m d a)

def runRule (j : Nat) (hj : j < 12) (m p : Term n) :=
  (algebra c.space c.gt c.L j hj).run (Fabric.Step.AuxFold.width m) (Fabric.Step.AuxFold.stack m) p

def atLeaf (j : Fin 8) (m d a : Term n) :
    Proof Δ (.eq (c.generated m d (cons (.numeral j.val) a))
      (c.runRule j.val (by omega) m (supplied c.lt c.gt j m d a))) := by
  refine Fabric.Step.AuxFold.reduce c.space c.gt c.L c.leaves (j := j.val) (by omega) ?_
  rw [Fabric.Step.AuxFold.branchEq]
  exact executeEq (algebra c.space c.gt c.L j.val (by omega)) (feedEq (c.leaves.term j) (tailAt _ _ _ _ _))

def plain (j : Nat) (hj : j < 5) (m d a : Term n)
    (h : Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt ⟨j,by omega⟩ m d a)) P)) :
    Proof Δ (same (c.channel m d (cons (.numeral j) a)) (Triple.output (P.symbols M P)
      (Fabric.atom j (model c.gt).principal (model c.gt).principal))) :=
  Fabric.Step.Fold.trans (liftEq (c.atLeaf ⟨j,by omega⟩ _ _ _))
    (Fabric.Step.Fold.basicOut c.space c.gt c.L _ _ h j hj)

def row (m d a : Term n)
    (h : Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt 5 m d a)) P)) :
    Proof Δ (same (c.channel m d (cons (.numeral 5) a)) (Triple.output (P.symbols M P)
      (Fabric.record (model c.gt).principal (model c.gt).subject (model c.gt).proof))) :=
  Fabric.Step.Fold.trans (liftEq (c.atLeaf 5 _ _ _)) (Fabric.Step.Fold.recordOut c.space c.gt c.L _ _ h)

def rel (j : Nat) (hj : j = 6 ∨ j = 7) (m d a : Term n)
    (h : Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt ⟨j,by omega⟩ m d a)) P)) :
    Proof Δ (same (c.channel m d (cons (.numeral j) a)) (Triple.output (P.symbols M P)
      (Fabric.atom j (model c.gt).principal (model c.gt).subject))) :=
  Fabric.Step.Fold.trans (liftEq (c.atLeaf ⟨j,by omega⟩ _ _ _))
    (Fabric.Step.Fold.relationOut c.space c.gt c.L _ _ h j hj)

def depth (j : Nat) (d : Term n) := if j = 11 then Term.unary .succ d else d

def singleRule (j : Nat) (hj : j = 8 ∨ j = 10 ∨ j = 11) (m d a : Term n) :
    Proof Δ (.eq (c.generated m d (cons (.numeral j) a))
      (c.runRule j (by omega) m (c.generated m (depth j d) a))) := by
  by_cases h : j = 8
  · subst j
    exact Fabric.Step.AuxFold.reduce c.space c.gt c.L c.leaves (j := 8) (by decide)
      (executeEq (algebra c.space c.gt c.L 8 (by decide)) (SeedDescent.DepthFold.unaryAt _ _ _ _ _))
  by_cases r : j = 10
  · subst j
    exact Fabric.Step.AuxFold.reduce c.space c.gt c.L c.leaves (j := 10) (by decide)
      (executeEq (algebra c.space c.gt c.L 10 (by decide)) (SeedDescent.DepthFold.unaryAt _ _ _ _ _))
  · have h' : j = 11 := by omega
    subst j
    exact Fabric.Step.AuxFold.reduce c.space c.gt c.L c.leaves (j := 11) (by decide)
      (executeEq (algebra c.space c.gt c.L 11 (by decide)) (SeedDescent.DepthFold.binderAt _ _ _ _ _))

def one (j : Nat) (hj : j = 8 ∨ j = 10 ∨ j = 11) (m d a : Term n) :
    let r := c.channel m (depth j d) a
    Proof Δ (same (c.channel m d (cons (.numeral j) a)) (Triple.output (r.symbols M r)
      (Fabric.single j (model c.gt)))) :=
  Fabric.Step.Fold.trans (liftEq (c.singleRule j hj m d a))
    (Fabric.Step.Fold.singleOut c.space c.gt c.L _ _ _ j hj)

def joinRule (m d a b : Term n) :
    Proof Δ (.eq (c.generated m d (split (.numeral 9) a b))
      (c.runRule 9 (by decide) m (Travel.pair (c.generated m d a) (c.generated m d b)))) := by
  let s := machine c.space c.gt c.L c.leaves
  let r := algebra c.space c.gt c.L 9 (by decide)
  have e := executeEq (Δ := Δ) r (binaryComp .pairCode _ _ _
    (leftAt s m d (.numeral 9) a b) (rightAt s m d (.numeral 9) a b))
  exact Fabric.Step.AuxFold.reduce c.space c.gt c.L c.leaves (j := 9) (by decide) e

def two (m d a b : Term n) :
    Proof Δ (same (c.channel m d (split (.numeral 9) a b))
      (Triple.output ((c.channel m d a).symbols M (c.channel m d b))
        (Fabric.both (model c.gt) (second c.lt)))) :=
  Fabric.Step.Fold.trans (liftEq (c.joinRule m d a b)) (Fabric.Step.Fold.joinOut c.space c.gt c.L _ _ _ _)
end Plan
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
