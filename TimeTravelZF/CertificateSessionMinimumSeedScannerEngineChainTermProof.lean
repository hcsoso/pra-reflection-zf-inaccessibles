import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainTermCases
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

open Bounds (inTerm)
variable {J : Formula 6}

def extend (d a p : Term n) (v : Fin 9 → Term n) : Fin 12 → Term n :=
  Fin.cases d (Fin.cases a (Fin.cases p v))

def vars (j : Fin 9) : Term 12 := .var j.succ.succ.succ
def shape (lt : 4 < M) := status lt vars (.var 0) (.var 1) (.var 2)

theorem expanded (lt : 4 < M) (v : Fin 9 → Term n) (d a p : Term n) :
    (shape lt).subst (extend d a p v) = status lt v d a p := by
  rw [shape,subStatus]
  rfl

def transport (h : Vector.Equal Δ v₀ v₁) (s : Proof Δ (status lt v₀ d a p₀)) :
    Proof Δ (status lt v₁ d a p₀) := by
  have eq : Vector.Equal Δ (extend d a p₀ v₀) (extend d a p₀ v₁) :=
    Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) h))
  rw [← expanded] at s ⊢
  exact Vector.Equal.formula eq (A := shape lt) (Report.plain ..) s

def run (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M)
    (h : Frame Δ w g x u e l) (ok : Proof Δ (inTerm (Descent.room (.binary .sub u l) d) a)) :
    Values Δ w g x (Paired.result lt (Travel.pair u l) d a) l d a := by
  let v := Report.inputs h
  let m := Vector.pack v
  have same := Vector.unpack (Δ := Δ) v
  have eq : Proof Δ (.eq (fst m) (.binary .sub u l)) := same 0
  have valid : Proof Δ (inTerm (SeedDescent.room m d) a) :=
    scopedBy (Script.Scan.needLive ok)
      (replaceBound (mapOne .succ (mapTwo .add eq.symmEq (.refl d))) (.refl _) (slotBound ok))
  have c := (casesProof lt lim).laws.termProof m d valid
  let p := (plan lt lim).rules.term m d a
  have accepted : Proof Δ ((check lt).accepts m d a p) := (check lt).decode c
  rw [checkEq] at accepted
  exact Report.read (transport same (accepted.impElim (Report.load h)))

def paramMove {μ ν : Term n} (lt : 4 < M) (hm : Proof Δ (.eq μ ν)) (d : Term n)
    (ha : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Paired.result lt μ d a) (Paired.result lt ν d b)) := by
  have eq : Proof Δ (.eq (WidthScan.key a d) (WidthScan.key b d)) :=
    Descent.keyEq d ha
  exact mapTwo _ eq hm

def readAt (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M)
    (h : Frame Δ w g x u e l) (ok : Proof Δ (inTerm (Descent.room (.binary .sub u l) d) a))
    (hm : Proof Δ (.eq μ (Travel.pair u l))) (ha : Proof Δ (.eq b a)) :
    Values Δ w g x (Paired.result lt μ d b) l d a :=
  Duo.cast (run lt lim h ok) (paramMove lt hm d ha).symmEq (.refl _) (.refl _)
end Terms
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
