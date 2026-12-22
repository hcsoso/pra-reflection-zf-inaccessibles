import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainDuo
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

def nearValues (h : Frame Δ w g x u e l) (lt : 4 < M) (μ : Term n)
    (eq : Proof Δ (.eq (.binary .sub d j₀) (.unary .succ a))) :
    Values Δ w g x (variableAt M μ d j₀) l d (cons .zero j₀) := by
  have ok : (port M (constant n) j₀).Good Δ := fun _ => fixedSymbol (.zero 3)
  let b := bareValue h.ctx h.hx lt j₀
  have ep : Proof Δ (.eq (variableAt M μ d j₀) (Paired.output (port M (constant n) j₀) (nearSite M))) :=
    selectSucc eq _ _
  let z := Term.binary .sub d (.unary .succ j₀)
  have t := bigger (liveEq eq.symmEq (.succNotZero _))
  have first := ((addSucc (Δ := Δ) (.unary .succ j₀) z).eqTrans (mapOne .succ t))
  have hc := posDiff (fitOfGap first)
  exact (Duo.out ok (nearSite M) b b).cast ep.symmEq (boundEq _ hc).symmEq (boundEq _ eq).symmEq

def hitValues (h : Frame Δ w g x u e l) (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M) (μ : Term n)
    (p : Proof Δ (.eq (.binary .sub d j₀) .zero)) (q : Proof Δ (.eq (.binary .sub j₀ d) .zero)) :
    Values Δ w g x (variableAt M μ d j₀) l d (cons .zero j₀) := by
  have ok : (port M (constant n) d).Good Δ := fun _ => fixedSymbol (.zero 3)
  have ep : Proof Δ (.eq (variableAt M μ d j₀) (Paired.output (port M (constant n) d) (hitSite M))) := by
    unfold variableAt
    exact (selectZero p _ _).eqTrans (selectZero q _ _)
  have head := bareValue h.ctx h.hx lt d
  have body := hitValue h.ctx h.hx lt lim h.read d
  let v := Duo.out ok (hitSite M) head body
  have hc := posDiff (x := d) (w := .unary .succ d) (fitOfGap (Δ := Δ) (addZero _))
  have j := mapTwo .nodeCode (Proof.refl (Δ := Δ) .zero) (bothSubZero p q)
  exact v.cast ep.symmEq ((boundEq _ hc).symmEq.eqTrans
    (mapTwo Substitution.raise (.refl _) (mapTwo DenialCode.termP j (.refl _))))
    (mapTwo Substitution.raise (.refl _) (mapTwo DenialCode.termP j (.refl _)))

def farBound (hi : Proof Δ (Internal.lower u (.unary .succ l)))
    (hj : Proof Δ (Internal.lower (Descent.room (.binary .sub u l) d) (.unary .succ j₀)))
    (p : Proof Δ (.eq (.binary .sub d j₀) .zero))
    (q : Proof Δ (Internal.lower j₀ (.unary .succ d))) :
    Proof Δ (Internal.lower (.binary .sub u (.unary .succ l))
      (.unary .succ (.binary .sub j₀ (.unary .succ d)))) := by
  have ht := replaceBound (posDiff hi) (mapOne .succ (posDiff q)) (SeedDenotation.offset hj p)
  exact withinFromSub ((subBoth _ _).symmEq.eqTrans
    ((mapTwo .sub (.refl _) ht.symmEq).eqTrans (subBound _ _)))

def farValues (h : Frame Δ w g x u e l) (lt : 4 < M) (hu : Proof Δ (.eq (fst μ) u))
    (hl : Proof Δ (.eq (snd μ) l))
    (hj : Proof Δ (Internal.lower (Descent.room (.binary .sub u l) d) (.unary .succ j₀)))
    (p : Proof Δ (.eq (.binary .sub d j₀) .zero)) (q : Proof Δ (.eq (.binary .sub j₀ d) (.unary .succ a))) :
    Values Δ w g x (variableAt M μ d j₀) l d (cons .zero j₀) := by
  let S := port M (savedProgram μ d j₀) .zero
  have ok : S.Good Δ := fun _ => RootCode.guardThreeOk _
  have ep : Proof Δ (.eq (variableAt M μ d j₀) (Paired.output S (farSite M))) := by
    unfold variableAt
    exact (selectZero p _ _).eqTrans (selectSucc q _ _)
  have bigger := TreeScan.bigger (liveEq q.symmEq (.succNotZero _))
  have ge := (mapTwo .sub (.refl _) bigger.symmEq).eqTrans (subBound _ _)
  have b := farValue lt h hu hl (farBound h.hi hj p bigger)
  have m := (mapTwo .add (.refl l) (posDiff bigger)).eqTrans
    ((addSucc _ _).eqTrans (succAdd l _).symmEq)
  exact (Duo.out ok (farSite M) b b).cast ep.symmEq (freeShift _ ge).symmEq
    ((freeShift _ p).eqTrans (uniMove _ (mapTwo .nodeCode (.refl _) (mapOne .succ m)))).symmEq
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
