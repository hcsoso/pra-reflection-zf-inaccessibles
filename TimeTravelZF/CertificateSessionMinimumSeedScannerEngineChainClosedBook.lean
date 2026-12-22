import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainClosedForm
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenWrap
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterChecked
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterBad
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
namespace Closed
open Bounds (inTerm)
variable {J : Formula 6}


open ScanTable.LaunchCode.ForEngine.Outer
def denotation (u e : Term n) := Arity.wrap 11 u (.binary AuxCode.base u e)
def self (u : Term n) : Proof Δ (.eq (.binary .sub u u) .zero) :=
  (mapTwo .sub (addZero u).symmEq (.refl u)).eqTrans (cancelFirst u .zero)

def closedBase (adm : Proof Δ (Uniform.admissible u e)) :
    Proof Δ (Arity.valid .zero (denotation u e)) :=
  Arity.widen (self u) (((Arity.closeAll _ _ _).impElim (Arity.base adm)).impElim (fitOfGap (addZero u)))

def rawBase (adm : Proof Δ (Uniform.admissible u e)) :
    Proof Δ (.eq (Evaluation.raw (.binary BookCode.bad u e)) (denotation u e)) := by
  have eq := (Consistency.expand _).eqTrans (Consistency.badEq adm)
  exact (ContextRead.move eq.symmEq).eqTrans
    ((NumberLift.growAll .number u _).impElim (NumberLift.base adm))

def bookRead (ctx : Proof Δ (envOk w g)) (adm : Proof Δ (Uniform.admissible u e)) :
    Link Δ w g (run (.binary BookCode.bad u e)) (translate .zero (denotation u e) .zero) := by
  let r : Link Δ w g (run (.binary BookCode.bad u e)) (target (Evaluation.raw (.binary BookCode.bad u e))) :=
    ⟨runOk _ (CodeValidity.badOk _ _),numeralOk _ _,Verify.apply ctx (TreeSyntax.badShape _ _)⟩
  exact Quote.chain ctx (Quote.cast r (.refl _) (mapOne Target.numerals (rawBase adm)))
    (Quote.Embed.sym ctx (Forms.closed ctx (closedBase adm)))

end Closed
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
