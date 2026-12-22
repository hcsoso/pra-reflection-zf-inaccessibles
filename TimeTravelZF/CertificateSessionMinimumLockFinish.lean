import TimeTravelZF.CertificateSessionMinimumLockBridge

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Pattern (Slots)
open Uniform.Fields.LaunchLog (firstWidth)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
set_option maxHeartbeats 400000

variable (b : Setup) (τ : Slots 2 31) (Γ : List (Formula 31)) (seed : Term 2 → Term 2)

/-- The original return checker is retained. A failed seed test supplies
    a width-zero proof, so the return checker must then take its fallback. -/
def protect := { b with
  scannerProof := secure b.k b.C b.ports b.z b.scan b.scannerProof τ Γ seed }

theorem both (e : Expressible b.scannerProof) (f : Expressible seed) :
    ∃ F, (b.protect τ Γ seed).valid F ∧
      Nonempty (((b.protect τ Γ seed).body F).OpenCase b.k) :=
  existsEscape (b := b.protect τ Γ seed)
    (secureExpr b.k b.C b.ports b.z b.scan b.scannerProof τ Γ seed e f)

def readerSend := controllerSend b.k (selector b.k b.C b.ports b.z) b.rest
def readerReply := controllerReply b.k (selector b.k b.C b.ports b.z) b.back

def seedRow (F : OpenData 33) (v : Template.Standard.Admissible Uniform.hypotheses τ firstWidth) :=
  checkedSeed b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan b.scannerProof
    τ Γ seed (b.selected F) v

theorem sameScanner (F : OpenData 33) :
    (pairedSymbols b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan b.scannerProof
      τ Γ seed (b.selected F)).scan =
    scanning b.k b.C b.ports b.z b.rest b.back b.orig b.scan
      (b.protect τ Γ seed).scannerProof (b.selected F) :=
  pairedScan b.k b.C b.ports b.z b.readerSend b.readerReply b.orig b.scan b.scannerProof
    τ Γ seed (b.selected F)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
