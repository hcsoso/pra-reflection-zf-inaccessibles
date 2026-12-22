import TimeTravelZF.CertificateSessionMinimumContextTableConcrete
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainFull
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


open DynamicSite.Callback (wrapped)
open Inaccessible.Induction (language)

def start (a b i g : Term n) :
    Proof Δ (.eq (NumberSaved.start (ChainCode.left a b i g)) a) :=
  (mapOne .leftCode (cellArgument .one 9 (.binary .pairCode a (Literal.numeral i))
    (TreeScan.push b g) (clashCell b (deniedCtx b (TreeScan.push b g))) .zero)).eqTrans (pairFields.left _ _)

def atNode (ctx : Proof Δ (envOk w g)) (adm : Proof Δ (Uniform.admissible u e))
    (hi : Proof Δ (Internal.lower u (.unary .succ l))) (hw : Proof Δ (.eq w (.unary .succ u)))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hd : Proof Δ (expression w d))
    (hc : Proof Δ (expression w f))
    (ea : Proof Δ (.eq a (translate (.unary .succ l) (MenuFormula.schema u e l) .one)))
    (ed : Proof Δ (.eq d (cons .zero (.unary .succ l)))) :
    Frame Δ w g (Numerics.node a b d f) u e l := by
  have v : ∀ j, Proof Δ (expression w (four a b d f j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hd (Fin.cases hc (fun i => Fin.elim0 i))))
  let z := ChainCode.left (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
  have p := Quote.fixed ctx v (start (.var 0) (.var 1) (.var 2) (.var 3))
  have q := Quote.fixed ctx v (Numerics.recover (a := .var 0) (b := .var 1) (d := .var 2) (g := .var 3) (x := z) (.refl _))
  exact ⟨ctx,nodeOk ha hb hd hc,adm,hi,hw,(Quote.cast p (.refl _) ea).row,Quote.cast q (.refl _) ed⟩

def applySite (s : DynamicSite) (k : Nat)
    (ctx : Proof Δ (envOk w g)) (hi : Proof Δ (Internal.lower u (.unary .succ l)))
    (hz : Proof Δ (symbolOk (.numeral 3) z))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hd : Proof Δ (expression w d))
    (hc : Proof Δ (expression w f)) (hn : Row Δ w g (negative a f))
    (h : Draw Δ w g (Numerics.node a b d f) (Fabric.Step.Fold.source s u e l) y₀ z₀)
    (ea : Proof Δ (.eq a y₀)) (eb : Proof Δ (.eq b z₀)) :
    Row Δ w g (Carry.read (active (production s) k z u e) (Numerics.node a b d f) (added b f)) :=
  acceptAll (DynamicSite.Callback.wrapped s) k ctx hz ha hb hd hc hi hn
    (Quote.cast h.head (.refl _) ea.symmEq).row (Quote.cast h.body (.refl _) eb.symmEq).row

def accept (ctx : Proof Δ (envOk w g)) (adm : Proof Δ (Uniform.admissible u e))
    (hi : Proof Δ (Internal.lower u (.unary .succ l))) (hw : Proof Δ (.eq w (.unary .succ u)))
    (hz : Proof Δ (symbolOk (.numeral 3) z))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hd : Proof Δ (expression w d))
    (hc : Proof Δ (expression w f))
    (ea : Proof Δ (.eq a (translate (.unary .succ l) (MenuFormula.schema u e l) .one)))
    (eb : Proof Δ (.eq b (translate l (MenuFormula.schema u e l) .zero)))
    (ed : Proof Δ (.eq d (cons .zero (.unary .succ l))))
    (hn : Row Δ w g (negative a f)) :
    Row Δ w g (Carry.read (active (production c.dynamic) k z u e) (Numerics.node a b d f) (added b f)) := by
  let h := atNode ctx adm hi hw ha hb hd hc ea ed
  let s := c.source h
  exact applySite c.dynamic k ctx hi hz ha hb hd hc hn s ea eb

def forWidth (h : Rule.Plan.capacity k ≤ M) (L : HistoryInduction.Language) : Plan k M :=
  ⟨Fabric.Step.AuxFold.fits (Rule.Plan.space h),Fabric.Step.AuxFold.wide (Rule.Plan.space h),
    Rule.Plan.large h,(Rule.Plan.termsBudget h).read,L⟩

def concrete (h : DynamicSite.Callback.Concrete.width k ≤ M) : Plan k M :=
  forWidth (DynamicSite.Callback.Concrete.room h) (language k)

theorem dynamicEq (h : DynamicSite.Callback.Concrete.width k ≤ M) :
    (concrete h).dynamic = DynamicSite.Callback.Concrete.site h := rfl
end Plan
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
