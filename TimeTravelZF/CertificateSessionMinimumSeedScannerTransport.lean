import TimeTravelZF.CertificateSessionMinimumSeedScannerSource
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

variable (z : Fields) (k : Nat) (u : Term 2)
def transcriptAt (hz : z.symbol = guardedRoot k u) (ctx : Proof hypotheses (envOk width G))
    (p : Row hypotheses width G (Uniform.source k))
    (l : Row hypotheses width G (leftReads k u)) (w : Row hypotheses width G (leftWidth k u)) :
    Row hypotheses width G (transcript z k (Safe.guardedScan k u)) := by
  have v := valid k u
  have h := p.cast (sourceEq k u)
  have a := (z.physicalValid k).valid 0 12
  have b := Pattern.exprProof _ v (branch k)
  have c := (z.physicalValid k).valid 0 14
  have d := Pattern.exprProof _ v (base k)
  have e := treeEq z k u hz ctx
  let y := z.physicalSlots k 0 14
  let same : Row hypotheses width G (equals y y) := ⟨_,reflRow ctx c⟩
  have eq := same.cast (Template.pairMove 1 (.refl _) (contextEq z k u))
  have scanner := Safe.scannerOk (Γ := hypotheses) k u
  have r := moveRead ctx scanner a b c d e eq (combined k u ctx h l)
  have s := moveWidth ctx a b e (combinedWidth k u ctx h w)
  exact ⟨_,pairRow ctx (Cut.validRead scanner a c) (widthOk a) r.check s.check⟩

open Slot.Launch (Symbols)
variable (P : Slot.Ports) (T : Symbols)
def atLaunch (hz : z.symbol = guardedRoot k u)
    (l : Row hypotheses width (((z.seedFields k P T).launching k).tail 0) (leftReads k u))
    (w : Row hypotheses width (((z.seedFields k P T).launching k).tail 0) (leftWidth k u)) :
    Template.HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      (transcript z k (Safe.guardedScan k u)) :=
  (transcriptAt z k u hz (((z.seedFields k P T).launching k).valid 0)
    ((z.seedFields k P T).proofInput k) l w).history _
end Initial
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
