import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWideThrough
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterSource
import TimeTravelZF.CertificateSessionMinimumSeedProposalReduction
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




namespace OpeningWidth
open ScanTable.LaunchCode.ForEngine.Outer


def lower (env : Proof Δ (envOk w g)) (ok : Proof Δ (TreeSyntax.ok x)) :
    Link Δ w g (Volumes.rawTree (run x)) (number (Evaluation.lower x)) := by
  let h : Link Δ w g (run x) (number (Evaluation.raw x)) :=
    ⟨runOk _ (TreeSyntax.recognized ok),numeralOk _ _,Verify.apply env ok⟩
  let p := unaryLink env lowerCode h
  let v : Fin 1 → Term n := fun _ => Evaluation.raw x
  let q := Quote.Embed.Arg.evaluate env v (lowered (.var 0))
  simp only [lowered,Term.subst_unary] at q
  exact Quote.chain env p q

def lifted (env : Proof Δ (envOk w g)) (h : Link Δ w g x (number a))
    (ok : Proof Δ (WidthScan.valid a d)) : Row Δ w g (wide x (number d)) := by
  let v := slots a d
  let u := slots x (number d)
  let t := WidthScan.run WidthScan.rule (.var (n := 2) 0) (.var 1)
  let l := Quote.Embed.Arg.rewriteTerm env u (Quote.nums v)
    (Fin.cases h (Fin.cases (Quote.same env (numeralOk _ _)) (fun j => Fin.elim0 j))) t
  let p := Quote.Embed.Arg.evaluate env v t
  simp only [t,WidthScan.run,WidthScan.key,WidthScan.reserve,TreeScan.Travel.pair,TreeScan.Travel.plus,
    Term.subst_unary,Term.subst_binary] at p
  let q := Quote.Embed.Arg.evaluate env v .one
  rw [Term.subst_one] at q
  exact (Quote.chain env l (Quote.chain env (Quote.cast p (.refl _) (mapOne Target.numerals ok))
    (Quote.Embed.sym env q))).row

def runs (k : Nat) (u : Term 2) (ok : Proof hypotheses (TreeSyntax.ok u))
    (wide : Proof hypotheses (WidthScan.valid (Evaluation.lower (OpenCode.assemble u)) width)) :
    MinimumFold.Pack.Physical.Setup.Runs (production (DynamicSite.Callback.Concrete.chosen k)) k u := by
  intro g env
  let E := production (DynamicSite.Callback.Concrete.chosen k)
  let valid := TreeSyntax.recognized ok
  let r := Positive.concreteRead (k := k) (M := DynamicSite.Callback.Concrete.width k) (Nat.le_refl _) u env
  let l := lifted env (lower env (TreeSyntax.assemble ok)) wide
  let f := Positive.openMatrix env (show Proof hypotheses (Uniform.admissible (.var 0) (.var 1))
    from .logical (.premise .zero))
  exact Links.Sweep.through E k u env valid (Chains.chainOK k) (Links.Trace.grouped k env f)
    (Volumes.readBook E k u env valid r)
    (Volumes.wideBook k u env valid (Wide.Closed.book env) l (Wide.chain k env))

end OpeningWidth
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
