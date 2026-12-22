import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainSigned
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

def pairKey (i : Term n) := TreeScan.Travel.pair (.unary .succ i) .zero

def sameLink (env : Proof Δ (envOk w g)) (i : Term n) :
    Link Δ w g (GroupCode.sameSlot i) (tr (.unary AuxCode.same (pairKey i)) .zero) := by
  let x := Term.unary .succ i
  let a := Term.unary (Source.atomP ZF.Bisimulation.same) (TreeScan.Rename.key x .zero)
  have u : Proof Δ (.eq (Quote.Embed.Arg.s i) (Arity.embedded a)) :=
    (renderOpen _).eqTrans (mapOne TriggerKeys.embedCode (translateAtom
      (Source.atomP ZF.Bisimulation.templates.equality) (Source.atomP ZF.Bisimulation.templates.membership) 0 (by decide) x .zero))
  have e := unaryComp TriggerKeys.embedCode (Source.atomP ZF.Bisimulation.same)
    (Fin.cases (pairKey i) Fin.elim0) (Δ := Δ) (.refl _)
  exact Quote.chain env (Quote.cast (atomLink env i) (.refl _)
    (mapOne Target.numerals (u.eqTrans e.symmEq)))
    (Quote.Embed.sym env (Closed.Forms.read env (Arity.sameAt .zero i)))

def literalEq (i : Term n) :
    Proof Δ (.eq (SeedDenotation.arithmetic (cons .zero i) .zero) (uni Literal.program (param i))) := by
  have e := freeEq (Δ := Δ) i .zero (zeroSub i)
  exact e.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (mapTwo .nodeCode (.refl _) (mapOne .succ (subZero i))) (.refl _)))))

def rowEq (i : Term n) (v : Fin 4 → Term n) (h : v 0 = param i) :
    Proof Δ (.eq (tr (split (.numeral 5) (cons .zero i) .zero) .zero)
      (Pattern.expr v (joinCode 5 (Literal.numeral (.var 0)) .zero))) := by
  have z : Proof Δ (.eq (target .zero) (.numeral (Target.N 0))) := Ground.unary (Δ := Δ) Target.numerals 0
  refine ((Arity.Instance.step5 _ _ _).eqTrans (tagMove 5 (binMove .pairCode (literalEq i)
    (z.eqTrans (SeedDenotation.numeralEq 0))))).eqTrans ?_
  rw [← h]
  exact liftPair 5 v (Literal.numeral (.var 0)) .zero

def repEq (i b : Term n) :
    Proof Δ (.eq (.binary AuxCode.rep i b)
      (cons (.numeral 10) (split (.numeral 9) (split (.numeral 5) (cons .zero i) .zero)
        (.unary AuxCode.same (pairKey i))))) := by
  let v := slots i b
  have p : Proof Δ (.eq (.app (.proj 0) v) i) := .equation (.proj 0 v)
  have z : Proof Δ (.eq (.app (.zero 2) v) .zero) := .equation (.zero v)
  have ev := wrapAt 5 (binaryComp .pairCode _ _ v (wrapAt 0 p) z)
  have ea := binaryComp .pairCode _ _ v (unaryComp .succ _ v p) z
  exact wrapAt 10 (wrapAt 9 (binaryComp .pairCode _ _ v ev (unaryComp AuxCode.same _ v ea)))

def argument (env : Proof Δ (envOk w g)) (i b : Term n) (hi : Proof Δ (expression w (param i))) :
    Link Δ w g (.unary GroupCode.argP i) (tr (.binary AuxCode.rep i b) .zero) := by
  let a := tr (.unary AuxCode.same (pairKey i)) .zero
  let v := four (param i) a (param i) a
  let t : Term 4 := joinCode 5 (Literal.numeral (.var 0)) .zero
  let r := fourLink env hi (sameLink env i)
  refine Quote.cast r (Groups.argEq i).symmEq (Proof.symmEq ?_)
  refine ((mapTwo InstanceCode.formulaP (repEq i b) (.refl .zero)).eqTrans
    (Arity.Instance.step10 _ _)).eqTrans ?_
  refine (tagMove 10 ((Arity.Instance.step9 _ _ _).eqTrans ?_)).eqTrans (liftOne 10 v (joinCode 9 t (.var 1)))
  exact (tagMove 9 (binMove .pairCode (rowEq i v rfl) (.refl a))).eqTrans (liftPair 9 v t (.var 1))

end Positive
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
