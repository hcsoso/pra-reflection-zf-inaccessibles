import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainRecursive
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

def base (x y : Term n) : Triple n := ⟨emit x,emit x,emit (target y)⟩

theorem subBase (σ : Fin n → Term m) :
    (Fabric.Step.pack (base x y) .zero).subst σ = Fabric.Step.pack (base (x.subst σ) (y.subst σ)) .zero := by
  simp only [Fabric.Step.pack,Travel.pair,base,emit,RootCode.guardThree,RootCode.guardTerm,Leaf.emit,
    SourceProgram.Checked.AllowanceRead.target,Pattern.substCons,Pattern.substNum,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

theorem subNum (σ : Fin n → Term m) :
    (target a).subst σ = target (a.subst σ) := Term.subst_unary _ _ _

theorem subPair (σ : Fin n → Term m) :
    (pair a b).subst σ = pair (a.subst σ) (b.subst σ) := by
  simp only [SeedDenotation.pair,Translation.bin,appCode,Pattern.substCons,Pattern.substNum,Term.subst_zero,Term.subst_one]

def baseOk (i : Term n) (r : Link Δ w g (applyAt (emit y) x) z) :
    Draw Δ w g x (base y i) z z :=
  ⟨⟨RootCode.guardThreeOk _,RootCode.guardThreeOk _,RootCode.guardThreeOk _⟩,r,r⟩

def inputPair (m d x : Term n) (j : Nat) (hj : j < 3) :
    Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt ⟨j,by omega⟩ m d x))
      (base (pair (target (fst x)) (target (snd x))) (snd x))) := by
  let t := Term.var (n := 3) 2
  have a : Proof Δ (same (Fabric.Step.data ((Fabric.Step.pack
      (base (pair (target (fst t)) (target (snd t))) (snd t)) .zero).subst (leafArgs m d x)))
      (base (pair (target (fst x)) (target (snd x))) (snd x))) := by
    rw [subBase,subPair,subNum,subNum]
    simp only [fst,snd,Term.subst_unary]
    exact Fabric.Step.Fold.unpack _ _
  match j with
  | 0 | 1 | 2 => exact a
  | _+3 => omega

def inputSingle (m d x : Term n) (j : Nat) (hj : j = 3 ∨ j = 4) :
    Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt ⟨j,by omega⟩ m d x))
      (base (target x) (snd x))) := by
  let t := Term.var (n := 3) 2
  have a : Proof Δ (same (Fabric.Step.data ((Fabric.Step.pack
      (base (target t) (snd t)) .zero).subst (leafArgs m d x))) (base (target x) (snd x))) := by
    rw [subBase,subNum]
    simp only [snd,Term.subst_unary]
    exact Fabric.Step.Fold.unpack _ _
  by_cases r : j = 3
  · subst j
    exact a
  · have h : j = 4 := by omega
    subst j
    exact a

def constantPair (j : Nat) (r : Term n) (h : Proof Δ (.eq (tr a d) (tag j (pair (target b) (target f))))) :
    Proof Δ (.eq (translate r a d) (tag j (pair (target b) (target f)))) :=
  (shiftPair r j h).eqTrans (binMove .nodeCode (.refl _)
    (binMove .pairCode (numeral _ _) (numeral _ _)))

def constantSingle (j : Nat) (r : Term n) (h : Proof Δ (.eq (tr a d) (tag j (target b)))) :
    Proof Δ (.eq (translate r a d) (tag j (target b))) :=
  (shift r j h).eqTrans (binMove .nodeCode (.refl _) (numeral _ _))

def atPair (h : Frame Δ w g x u e l) (j : Nat) (hj : j < 3) (d a b : Term n)
    (eq : ∀ d : Term n, Proof Δ (.eq (tr (split (.numeral j) a b) d) (tag j (pair (target a) (target b))))) :
    c.Output Δ w g x u l d (split (.numeral j) a b) := by
  let t := Travel.pair a b
  have r := Fixed.emittedPair h.ctx h.hx (fst t) (snd t)
  have q := Quote.cast r (.refl _) (binMove .pairCode
    (mapOne Target.numerals (pairFields.left a b)) (mapOne Target.numerals (pairFields.right a b)))
  let p := simple h.ctx h.hx c.lt (baseOk (snd t) q) j c.gt
  exact p.cast (c.plain j (by omega) _ _ _ (c.inputPair _ _ _ j hj))
    (constantPair j _ (eq _)).symmEq (constantPair j _ (eq _)).symmEq

def atSingle (h : Frame Δ w g x u e l) (j : Nat) (hj : j = 3 ∨ j = 4) (d a : Term n)
    (eq : ∀ d : Term n, Proof Δ (.eq (tr (cons (.numeral j) a) d) (tag j (target a)))) :
    c.Output Δ w g x u l d (cons (.numeral j) a) := by
  let p := simple h.ctx h.hx c.lt (baseOk (snd a) (Fixed.emitted h.ctx h.hx a)) j c.gt
  exact p.cast (c.plain j (by omega) _ _ _ (c.inputSingle _ _ _ j hj))
    (constantSingle j _ (eq _)).symmEq (constantSingle j _ (eq _)).symmEq
end Plan
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
