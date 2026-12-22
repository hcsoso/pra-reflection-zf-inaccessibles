import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainSyntaxRun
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
open Terms (extend vars)
open Arity.Script (Cell item guard)
variable {j₁ : Fin 12}

def product (v : Fin 9 → Term n) (d a : Term n) := c.generated (arg (v 4) (v 6)) d a

def status (v : Fin 9 → Term n) (d a p : Term n) :=
  let r := c.product v d a
  Formula.conj (symbolOk (.numeral 3) (fst (snd r)))
    (Report.both (v 1) (v 2) (v 3) (fst r) (translate (.unary .succ (v 6)) a (.unary .succ d))
      (translate (v 6) a d) p)

theorem free (v : Fin 9 → Term n) (d a p : Term n) : QuantifierFree (c.status v d a p) :=
  .conj (.eq _ _) (Report.plain ..)

theorem subStatus (σ : Fin n → Term m) :
    (c.status v₀ d a p₀).subst σ =
      c.status (fun i => (v₀ i).subst σ) (d.subst σ) (a.subst σ) (p₀.subst σ) := by
  simp only [status,product,Report.sub,generated,Fabric.Step.AuxFold.result,runSub,arg,Fabric.Step.AuxFold.input,
    symbolOk,translate,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Pattern.substNum]

def check : Check where
  formula := .imp (ready (Vector.read (.var 0) 9))
    (c.status (Vector.read (.var 0) 9) (.var 1) (.var 2) (.var 3))
  plain := .imp (Report.readyPlain _) (c.free ..)

theorem checkEq (z d a p : Term n) :
    c.check.accepts z d a p = Formula.imp (ready (Terms.args z)) (c.status (Terms.args z) d a p) := by
  simp only [Check.accepts,check,Formula.subst,Report.subReady,subStatus,Vector.subRead]
  rfl

def Result (v : Fin 9 → Term n) (d a : Term n) (Δ : List (Formula n)) :=
  c.Output Δ (v 1) (v 2) (v 3) (v 4) (v 6) d a

def decode (h : Proof Δ (c.status v₀ d a p₀)) : c.Result v₀ d a Δ := by
  let r := Report.read h.conjRight
  exact ⟨⟨r.valid.head,r.valid.body,h.conjLeft⟩,r.head,r.body⟩

def pass (h : Proof Δ (c.check.accepts z d a p₀)) (r : Proof Δ (ready (Terms.args z))) :
    c.Result (Terms.args z) d a Δ := by
  rw [checkEq] at h
  exact c.decode (h.impElim r)

def duo (h : c.Result v₀ d a Δ) :
    Duo Δ (v₀ 1) (v₀ 2) (v₀ 3) (fst (c.product v₀ d a))
      (translate (.unary .succ (v₀ 6)) a (.unary .succ d)) (translate (v₀ 6) a d) :=
  ⟨⟨h.valid.head,h.valid.body,h.valid.head⟩,h.head,h.body⟩

def send (h : c.Result v₀ d a Δ) : Proof Δ (c.status v₀ d a (Report.code (c.duo h))) :=
  .conjIntro h.valid.tree (Report.write (c.duo h))

def shape := c.status vars (.var 0) (.var 1) (.var 2)
theorem expanded (v : Fin 9 → Term n) (d a p : Term n) :
    c.shape.subst (extend d a p v) = c.status v d a p := by
  rw [shape,subStatus]
  rfl

def transport (h : Vector.Equal Δ v₀ v₁) (s : Proof Δ (c.status v₀ d a p₀)) :
    Proof Δ (c.status v₁ d a p₀) := by
  have eq : Vector.Equal Δ (extend d a p₀ v₀) (extend d a p₀ v₁) :=
    Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) h))
  rw [← expanded] at s ⊢
  exact Vector.Equal.formula eq (A := c.shape) (c.free ..) s

def scope (j : Fin 12) := [ready (Terms.args (.var (n := 6) 0)),guard c.check j]
def buildCell (j : Fin 12)
    (h : c.Result (Terms.args (.var 0)) (.var 1) (item j (.var 2) (.var 3)) (c.scope j)) :
    Cell c.check j := by
  refine ⟨Report.code (c.duo h),?_⟩
  rw [checkEq]
  exact .impIntro (c.send h)

def env (j : Fin 12) : Proof (c.scope j) (ready (Terms.args (.var 0))) := .logical (.premise .zero)
def side (j : Fin 12) : Proof (c.scope j) (guard c.check j) := PRA.under _ (.logical (.premise .zero))
def frame (j : Fin 12) := Report.frame (c.env j)
def bound (j : Fin 12) :
    let v := Terms.args (.var (n := 6) 0)
    Proof (c.scope j) (Arity.valid (Descent.room (.binary .sub (v 4) (v 6)) (.var 1))
      (item j (.var 2) (.var 3))) :=
  Arity.widen (mapTwo .add (c.env j).conjLeft (.refl _)) (c.side j).conjLeft
end Plan
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
