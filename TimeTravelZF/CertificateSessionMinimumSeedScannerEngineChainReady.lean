import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScopeBody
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


namespace Positive
open TreeScan.Rename
open Arity.Instance (tr)
open ObjectRoom.Instantiate (liftOne liftPair tagMove)
open BodyInduction (holds)
open SourceProgram.Checked (runMove)
open PathFold.Packed
open Quote.Embed (quoted interpreted)
open Quote.Embed.Arg (fourLink atomLink)
open GroupCode (param)
variable {ι : Term n}

def scope : Proof hypotheses (ObjectRoom.valid width ObjectCode.body) :=
  ObjectRoom.body (.logical (.premise .zero)) (BodyInduction.Scope.body (.logical (.premise .zero)))

def concreteRead (h : DynamicSite.Callback.Concrete.width k ≤ M) (u : Term 2)
    (env : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (Carry.read ((production (DynamicSite.Callback.Concrete.site h)).arm k u)
      (ObjectCode.chain k) (BookCode.start k)) :=
  readChain (Channels.Plan.concrete h) u env scope

def openMatrix (env : Proof Δ (envOk w g)) (adm : Proof Δ (Uniform.admissible u e)) :
    Row Δ w g (Links.fits (GroupCode.value (.binary EmbeddedCode.matrix u e)) (number (.unary .succ u))) := by
  let t := Quote.Expose.body u e
  have ok := Arity.move (renderOpen t) (Arity.embedRead (Quote.Embed.translated Arity.closed .zero adm))
  let p := Quote.chain env (matrix env adm) (Closed.Forms.read env ok)
  exact Links.Trace.moveLink env (numeralOk _ _) (Quote.Embed.sym env p)
    (Links.Trace.ground env (WidthScan.Compiler.render (BodyInduction.Scope.body adm)))

end Positive
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
