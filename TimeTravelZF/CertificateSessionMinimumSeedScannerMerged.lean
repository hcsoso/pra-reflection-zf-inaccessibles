import TimeTravelZF.CertificateSessionMinimumSeedScannerCutRoot
import TimeTravelZF.CertificateSessionMinimumSeedScannerOldAccept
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

open Safe (inner oldRead oldWidth oldAccept armValid promote)
def inputs (k : Nat) (u : Term 2) :=
  four (cons .zero .zero) RootCut.target DenialCode.code (safe width (script k u))

def valid (k : Nat) (u : Term 2) :
    ∀ i, Proof hypotheses (expression width (inputs k u i)) :=
  fieldsOk (safeOk _ _)

def expected (k : Nat) (u : Term 2) :=
  let xs := inputs k u
  Pattern.form (direct xs) (Safe.Old.check k)

def leftReads (k : Nat) (u : Term 2) :=
  let xs := inputs k u
  reads (inner k u) (xs 3) (Pattern.expr xs (push target (base k)))

def leftWidth (k : Nat) (u : Term 2) :=
  Pattern.form (direct (inputs k u)) (WidthScan.valid (.var 3) .zero)

def combined (k : Nat) (u : Term 2) (ctx : Proof hypotheses (envOk width G))
    (p : Row hypotheses width G (expected k u))
    (l : Row hypotheses width G (leftReads k u)) :
    let xs := inputs k u
    Row hypotheses width G (reads (Safe.guardedScan k u) (Pattern.expr xs (branch k))
      (Pattern.expr xs (base k))) := by
  have v := valid k u
  have r := oldRead k u ctx (v 0) (v 1) (v 2) (v 3) p
  have hit := viaCut k ctx (armValid k u) v l r
  exact promote k u ctx (Pattern.exprProof _ v _) (Pattern.exprProof _ v _) hit

def combinedWidth (k : Nat) (u : Term 2) (ctx : Proof hypotheses (envOk width G))
    (p : Row hypotheses width G (expected k u))
    (l : Row hypotheses width G (leftWidth k u)) :
    Row hypotheses width G (widthCode (Pattern.expr (inputs k u) (branch k))) := by
  have v := valid k u
  have r := oldWidth k ctx (v 0) (v 1) (v 2) (v 3) p
  have f := oldAccept k ctx (v 0) (v 1) (v 2) (v 3) p
  rw [← widthOn]
  exact viaWidth k ctx v f l r
end Initial
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
