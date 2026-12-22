import TimeTravelZF.CertificateSessionMinimumSeedScannerMove
import TimeTravelZF.CertificateSessionMinimumSeedScannerOldRead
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
set_option maxHeartbeats 160000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Initial
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

open TreeScan.Travel.Agreement
open Transfer
open RootCut (four)
variable {Γ : List (Formula 2)} {W G A B C D P T Z L R X : Term 2}

open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
variable (z : Fields) (k : Nat) (u : Term 2)

def rootSite (k : Nat) : Term 4 := Launch.root k (.var 2) (.var 1)

theorem priorCtx : (SeedInput.prior k (rootSite k)).ctx = Denial.context k := by
  cases k with
  | zero => rfl
  | succ j => exact RootCut.contextSub (j+1) (Fin.cases (rootSite (j+1)) Fin.elim0)

theorem closed (xs : Fin m → Term 2) (ys : Fin n → Term 2) :
    Pattern.expr xs (Denial.context k) = Pattern.expr ys (Denial.context k) := by
  have e := plugged xs (Fin.elim0 : Fin 0 → Term m) (Denial.context k)
  have h := plugged ys (Fin.elim0 : Fin 0 → Term n) (Denial.context k)
  rw [RootCut.contextSub] at h e
  rw [h,e]
  congr 1
  funext j
  exact Fin.elim0 j

def negate (xs : Fin 4 → Term 2) (a : Proof hypotheses (.eq (xs 0) actualCode)) :
    Proof hypotheses (.eq (Pattern.expr xs (TreeScan.tagTerm 8 (.var 0))) DenialCode.code) := by
  have h := SeedDenotation.numeralEq (Δ := hypotheses) 8
  have l : Proof hypotheses (.eq (Pattern.expr xs (.numeral 8)) (.numeral (Target.N 8))) := h.symmEq
  have v := a.eqTrans SeedDenotation.actualCodeEq
  exact (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode l (mapTwo .nodeCode v (.refl _)))))).eqTrans denialEq.symmEq

def contextEq :
    Proof hypotheses (.eq (z.physicalSlots k 0 14) (Pattern.expr (inputs k u) (base k))) := by
  let σ := withFormula z k 0
  change Proof hypotheses (.eq (Pattern.expr σ (push (TreeScan.tagTerm 8 (.var 0))
    (SeedInput.prior k (rootSite k)).ctx)) _)
  rw [priorCtx]
  have e := closed k σ (inputs k u)
  have v := negate σ (.refl _)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode v (mapTwo .nodeCode (show Proof hypotheses (.eq (Pattern.expr σ (Denial.context k))
      (Pattern.expr (inputs k u) (Denial.context k))) from by rw [e]; exact .refl _) (.refl _)))))

end Initial
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
