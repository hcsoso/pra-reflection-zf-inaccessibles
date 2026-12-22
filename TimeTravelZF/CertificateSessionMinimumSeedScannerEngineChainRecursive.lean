import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainOutput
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

def Output (Δ : List (Formula n)) (w g x u l d a : Term n) :=
  Draw Δ w g x (c.channel (arg u l) d a)
    (translate (.unary .succ l) a (.unary .succ d)) (translate l a d)

def shift (r : Term n) (j : Nat) (h : Proof Δ (.eq (tr a d) (tag j b))) :
    Proof Δ (.eq (translate r a d) (tag j (ClaimCode.Path.raised r b))) :=
  (mapTwo Substitution.raise (.refl _) h).eqTrans (raiseTag _ _ _)

def shiftPair (r : Term n) (j : Nat) (h : Proof Δ (.eq (tr a d) (tag j (pair b f)))) :
    Proof Δ (.eq (translate r a d) (tag j (pair (ClaimCode.Path.raised r b)
      (ClaimCode.Path.raised r f)))) :=
  (shift r j h).eqTrans (binMove .nodeCode (.refl _) (raisePair r _ _))

def at8 (h : Frame Δ w g x u e l) (p : c.Output Δ w g x u l d a) :
    c.Output Δ w g x u l d (cons (.numeral 8) a) :=
  (single h.ctx h.hx c.lt p 8 c.gt).cast (c.one 8 (by decide) _ _ _)
    (shift _ 8 (step8 _ _)).symmEq (shift _ 8 (step8 _ _)).symmEq

def at10 (h : Frame Δ w g x u e l) (p : c.Output Δ w g x u l d a) :
    c.Output Δ w g x u l d (cons (.numeral 10) a) :=
  (single h.ctx h.hx c.lt p 10 c.gt).cast (c.one 10 (by decide) _ _ _)
    (shift _ 10 (step10 _ _)).symmEq (shift _ 10 (step10 _ _)).symmEq

def at11 (h : Frame Δ w g x u e l) (p : c.Output Δ w g x u l (.unary .succ d) a) :
    c.Output Δ w g x u l d (cons (.numeral 11) a) :=
  (single h.ctx h.hx c.lt p 11 c.gt).cast (c.one 11 (by decide) _ _ _)
    (shift _ 11 (step11 _ _)).symmEq (shift _ 11 (step11 _ _)).symmEq

def at9 (h : Frame Δ w g x u e l) (p : c.Output Δ w g x u l d a) (q : c.Output Δ w g x u l d b) :
    c.Output Δ w g x u l d (split (.numeral 9) a b) :=
  (join h.ctx h.hx c.lt p q c.gt).cast (c.two _ _ _ _)
    (shiftPair _ 9 (step9 _ _ _)).symmEq (shiftPair _ 9 (step9 _ _ _)).symmEq

def shift5 (r d a b : Term n) :
    Proof Δ (.eq (translate r (split (.numeral 5) a b) d)
      (tag 5 (pair (translated r d a) (target b)))) :=
  (shiftPair r 5 (step5 _ _ _)).eqTrans
    (binMove .nodeCode (.refl _) (binMove .pairCode (.refl _) (numeral r b)))

def at5 (h : Frame Δ w g x u e l) (ok : Proof Δ (inTerm (Descent.room (.binary .sub u l) d) a))
    (b : Term n) : c.Output Δ w g x u l d (split (.numeral 5) a b) := by
  let t := Travel.pair a b
  let m := arg u l
  let p := atTerm c.lt c.lim h ok (pairFields.left a b)
  let q := entered p (snd t)
  have i := Quote.cast (Fixed.emitted h.ctx h.hx (snd t)) (.refl _)
    (mapOne Target.numerals (pairFields.right a b))
  let r := record h.ctx h.hx c.lt q i c.gt
  have input : Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt 5 m d t))
      (entry (terms c.lt (Fabric.Step.AuxFold.params m) d (fst t)) (snd t))) := by
    rw [supplied5]
    exact Fabric.Step.Fold.unpack _ _
  exact r.cast (c.row _ _ _ input) (shift5 _ _ _ _).symmEq (shift5 _ _ _ _).symmEq

def atRel (j : Nat) (hj : j = 6 ∨ j = 7)
    (h : Frame Δ w g x u e l) (ok : Proof Δ (inTerm (Descent.room (.binary .sub u l) d) a))
    (ok' : Proof Δ (inTerm (Descent.room (.binary .sub u l) d) b))
    (eq : ∀ d : Term n, Proof Δ (.eq (tr (split (.numeral j) a b) d)
      (tag j (pair (SeedDenotation.arithmetic a d) (SeedDenotation.arithmetic b d))))) :
    c.Output Δ w g x u l d (split (.numeral j) a b) := by
  let t := Travel.pair a b
  let m := arg u l
  let p := atTerm c.lt c.lim h ok (pairFields.left a b)
  let q := atTerm c.lt c.lim h ok' (pairFields.right a b)
  let r := atom h.ctx h.hx c.lt (paired h.ctx h.hx c.lt p q c.gt) j c.gt
  have input : Proof Δ (same (Fabric.Step.data (supplied c.lt c.gt ⟨j,by omega⟩ m d t))
      (relation c.gt (terms c.lt (Fabric.Step.AuxFold.params m) d (fst t))
        (terms c.lt (Fabric.Step.AuxFold.params m) d (snd t)))) := by
    have z := suppliedPair c.lt c.gt m d t
    have lab : Proof Δ (same (Fabric.Step.data ((((Paired.terms c.lt).relation c.gt (.var (n := 3) 0)
        (.var 1) (.var 2)).subst (leafArgs m d t))))
      (relation c.gt (terms c.lt (Fabric.Step.AuxFold.params m) d (fst t))
        (terms c.lt (Fabric.Step.AuxFold.params m) d (snd t)))) := by
      rw [z]
      exact Fabric.Step.Fold.unpack _ _
    by_cases ha : j = 6
    · subst j
      exact lab
    · have hb : j = 7 := by omega
      subst j
      exact lab
  exact r.cast (c.rel j hj _ _ _ input) (shiftPair _ j (eq _)).symmEq (shiftPair _ j (eq _)).symmEq
end Plan
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
