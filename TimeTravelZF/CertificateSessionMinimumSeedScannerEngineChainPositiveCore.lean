import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPositiveArg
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

def combined (env : Proof Δ (envOk w g)) (h : Link Δ w g a (tr x .zero))
    (l : Link Δ w g b (tr y .zero)) :
    Link Δ w g (GroupCode.join a b) (tr (split (.numeral 9) x y) .zero) :=
  Quote.cast (tagLink env 9 (binaryLink env .pairCode h l)) (Groups.joinEq a b).symmEq
    (Arity.Instance.step9 _ _ _).symmEq

def rightMove (h : Link Δ w g a (tr x .zero)) (e : Proof Δ (.eq y x)) :
    Link Δ w g a (tr y .zero) := Quote.cast h (.refl _) (mapTwo InstanceCode.formulaP e.symmEq (.refl _))

def matrix (env : Proof Δ (envOk w g)) (adm : Proof Δ (Uniform.admissible u e)) :
    Link Δ w g (GroupCode.value (.binary EmbeddedCode.matrix u e))
      (tr (rendered (Quote.Expose.body u e)) .zero) := by
  let t := Quote.Expose.body u e
  have z := quoted env (Quote.Embed.translated Quote.Embed.closed (TreeScan.Travel.pair w g) adm)
  have eq : Proof Δ (.eq (.binary EmbeddedCode.matrix u e) (Quote.Embed.shape (Pure.image t))) :=
    (unaryComp EmbeddedCode.interpreted _ (slots u e) (.refl _)).eqTrans (interpreted _)
  have ok := Arity.move (renderOpen t) (Arity.embedRead (Quote.Embed.translated Arity.closed .zero adm))
  exact Quote.chain env (Quote.cast z (runMove eq.symmEq) (mapOne Target.numerals (renderOpen t).symmEq))
    (Quote.Embed.sym env (Closed.Forms.read env ok))

def least (env : Proof Δ (envOk w g)) (u : Term n) :
    Link Δ w g (GroupCode.value (.unary EmbeddedCode.least u))
      (tr (rendered (Quote.Embed.Least.symbol u)) .zero) :=
  Quote.chain env (Quote.Embed.Least.endLink env u)
    (Quote.Embed.sym env (Closed.Forms.read env (Arity.least .zero u)))

def coreRaw (u e : Term n) :=
  split (.numeral 9) (rendered (Quote.Embed.Least.symbol u))
    (split (.numeral 9) (rendered (Quote.Expose.body u e)) (cons (.numeral 8) (Arity.signed e)))

def payloadEq (m x : Term n) : Proof Δ (.eq (.binary AuxCode.payload m x) (coreRaw m x)) := by
  let v := slots m x
  have e : Proof Δ (.eq (.app (.proj 0) v) m) := .equation (.proj 0 v)
  have l := unaryComp AuxCode.least _ v e
  have l' := unaryComp (Source.render ZF.Bisimulation.templates) EmbeddedCode.leastZF (Fin.cases m Fin.elim0) (Δ := Δ) (.refl _)
  have m' := unaryComp (Source.render ZF.Bisimulation.templates) (ArithmeticTranslation.bodyAt valuePair) v (Δ := Δ) (.refl _)
  have u := binaryComp AuxCode.signed _ _ v (Δ := Δ) (.equation (.proj 1 v)) (.equation (.zero v))
  exact wrapAt 9 (binaryComp .pairCode _ _ v (l.eqTrans l')
    (wrapAt 9 (binaryComp .pairCode _ _ v m' (wrapAt 8 u))))

def core (env : Proof hypotheses (envOk width G)) :
    Link hypotheses width G GroupCode.core (tr (.binary AuxCode.payload (.var 0) (.var 1)) .zero) := by
  have adm : Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  have d : Link hypotheses width G DenialCode.code (tr (cons (.numeral 8) (Arity.signed (.var 1))) .zero) :=
    Quote.cast (Quote.same env denialOk) (.refl _) (denialEq.eqTrans
      (((Arity.Instance.step8 _ _).eqTrans (tagMove 8 (ObjectRoom.Signed.read adm).conjRight)).symmEq))
  exact rightMove (combined env (least env (.var 0)) (combined env (matrix env adm) d)) (payloadEq _ _)

end Positive
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
