import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPositiveCore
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

open TreeScan (incBound)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
def advance (env : Proof Δ (envOk (.unary .succ d) g)) (lt : Proof Δ (Internal.lower d (.unary .succ ι)))
    (h : Link Δ (.unary .succ d) g (.binary GroupCode.rows ι a) (tr (Arity.link ι b) .zero)) :
    Link Δ (.unary .succ d) g (.binary GroupCode.rows (.unary .succ ι) a)
      (tr (Arity.link (.unary .succ ι) b) .zero) := by
  let t := Arity.link ι b
  let v := Scan.inputs ι t b
  have e := (recStep (Δ := Δ) ι b (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp AuxCode.link _ _ v (.equation (.proj 0 v)) (.equation (.proj 1 v)))
  have z := (BodyInduction.appPair 9 AuxCode.rep (.proj 1) (slots ι t) (Δ := Δ)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (.equation (.proj 1 _))))
  exact Quote.cast (rightMove (combined env (argument env ι t (variableOk (incBound lt))) h) (e.eqTrans z))
    (Groups.stepEq _ _).symmEq (.refl _)

def iterator : RowIteration 3 where
  claim v i p := .conj (envOk (.unary .succ (v 0)) (v 1))
    (Report.link (.unary .succ (v 0)) (v 1) (.binary GroupCode.rows i (v 2)) (tr (Arity.link i (v 3)) .zero) p)
  free _ _ _ := .conj (.eq _ _) (Report.linkPlain ..)
  sub := by
    intro n m v i p σ
    simp only [envOk,Report.subLink,Formula.subst,Arity.link,tr,Term.subst_binary,
      Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst]
  move := by
    intro n Γ v i a b e h
    exact .conjIntro h.conjLeft (Report.linkMove e h.conjRight)

def turn : iterator.Step := by
  have h : Proof [iterator.input] iterator.input := .logical (.premise .zero)
  let l := advance h.conjRight.conjLeft h.conjLeft (Report.get h.conjRight.conjRight)
  exact ⟨_,.conjIntro h.conjRight.conjLeft (Report.put l)⟩

def allRows (env : Proof Δ (envOk (.unary .succ d) g)) (h : Link Δ (.unary .succ d) g a (tr b .zero)) :
    Link Δ (.unary .succ d) g (.binary GroupCode.rows d a) (tr (Arity.link d b) .zero)
    := by
  let v := four d g a b
  have r := (recBase (Δ := Δ) a (.proj 0) (GroupCode.step GroupCode.argP GroupCode.joinP)).eqTrans (.equation (.proj 0 _))
  have q := (recBase (Δ := Δ) b (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans (.equation (.proj 0 _))
  let l := Quote.cast (rightMove h q) r.symmEq (.refl _)
  have p : Proof Δ (iterator.claim v .zero l.row.code) := .conjIntro env (Report.put l)
  exact Report.get (iterator.finish turn p).conjRight

def body (env : Proof hypotheses (envOk width G)) :
    Link hypotheses width G GroupCode.target (translate .zero ObjectCode.body .zero) := by
  let l := allRows env (core env)
  have e := binaryComp AuxCode.rows _ _ (slots (.var (n := 2) 0) (.var 1)) (Δ := hypotheses)
    (.equation (.proj 0 _)) (Proof.refl (.binary AuxCode.payload (.var 0) (.var 1)))
  exact Quote.cast (rightMove l e) (.refl _) (Walk.raisedZero _).symmEq

end Positive
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
