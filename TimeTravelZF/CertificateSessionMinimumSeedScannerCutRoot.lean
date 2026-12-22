import TimeTravelZF.CertificateSessionMinimumSeedScannerCutFinish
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

def base (k : Nat) : Term 4 := push (.var 2) (Denial.context k)
def target : Term 4 := TreeScan.rendered (.var 1)
def old (k : Nat) := Specialize.oldTree k (.var 0) (.var 1) (deniedCtx target (base k))
def branch (k : Nat) := RootCut.frame k (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def parts (k : Nat) (xs : Fin 4 → Term 2) :=
  four (Pattern.expr xs target) (Pattern.expr xs (base k)) (xs 3) (Pattern.expr xs (old k))
def fits {xs : Fin 4 → Term 2} (k : Nat) (h : ∀ i, Proof Γ (expression W (xs i))) :
    ∀ i, Proof Γ (expression W (parts k xs i)) :=
  Safe.fourOk (Pattern.exprProof xs h target) (Pattern.exprProof xs h (base k))
    (h 3) (Pattern.exprProof xs h (old k))

def pick (k : Nat) : Fin 4 → Term 4 := four target (base k) (.var 3) (old k)
theorem onParts (k : Nat) (xs : Fin 4 → Term 2) (u : Term 4) :
    Pattern.expr (parts k xs) u = Pattern.expr xs (u.subst (pick k)) := by
  rw [plugged]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) i <;> rfl

theorem leftEq (k : Nat) : Cut.leftCtx.subst (pick k) = push target (base k) := by
  rw [Cut.leftCtx,push,Term.subst_binary]; rfl

theorem rightEq (k : Nat) : Cut.rightCtx.subst (pick k) = deniedCtx target (base k) := by
  simp only [Cut.rightCtx,deniedCtx,push,TreeScan.tagTerm,Term.subst_binary,Pattern.substNum]
  rfl

theorem cellEq (k : Nat) : Cut.staticCell.subst (pick k) = branch k := by
  simp only [Cut.staticCell,cutCell,Stock.cellTerm,TreeScan.tagTerm,Term.subst_binary,Pattern.substNum]
  rfl

def viaCut (k : Nat) (ctx : Proof Γ (envOk W G))
    (hx : Proof Γ (symbolOk (.numeral 3) X)) {xs : Fin 4 → Term 2}
    (h : ∀ i, Proof Γ (expression W (xs i)))
    (l : Row Γ W G (reads (ScannerCode.scanner X) (xs 3)
      (Pattern.expr xs (push target (base k)))))
    (r : Row Γ W G (reads (ScannerCode.scanner X) (Pattern.expr xs (old k))
      (Pattern.expr xs (deniedCtx target (base k))))) :
    Row Γ W G (reads (ScannerCode.scanner X) (Pattern.expr xs (branch k))
      (Pattern.expr xs (base k))) :=
  by
    have l' : Row Γ W G (reads (ScannerCode.scanner X) (parts k xs 2)
        (Pattern.expr (parts k xs) Cut.leftCtx)) := by
      rw [onParts,leftEq]; exact l
    have r' : Row Γ W G (reads (ScannerCode.scanner X) (parts k xs 3)
        (Pattern.expr (parts k xs) Cut.rightCtx)) := by
      rw [onParts,rightEq]; exact r
    have h' := Cut.finish ctx hx (fits k h) l' r'
    rw [onParts,cellEq] at h'
    exact h'

def widthCode (x : Term 2) := Pattern.form (direct (fun _ : Fin 1 => x)) (WidthScan.valid (.var 0) .zero)

theorem widthOn (σ : Fin m → Term 2) (x : Term m) :
    Pattern.form (direct σ) (WidthScan.valid x .zero) = widthCode (Pattern.expr σ x) := rfl

theorem acceptOn (σ : Fin m → Term 2) (x : Term m) :
    Pattern.form (direct σ) (ObjectWalk.DiagonalRead.accepts .zero x) =
    Pattern.form (direct (fun _ : Fin 1 => Pattern.expr σ x)) (ObjectWalk.DiagonalRead.accepts .zero (.var 0)) := rfl

def viaWidth (k : Nat) (ctx : Proof Γ (envOk W G)) {xs : Fin 4 → Term 2}
    (h : ∀ i, Proof Γ (expression W (xs i)))
    (p : Row Γ W G (Pattern.form (direct xs) (ObjectWalk.DiagonalRead.accepts .zero target)))
    (l : Row Γ W G (Pattern.form (direct xs) (WidthScan.valid (.var 3) .zero)))
    (r : Row Γ W G (Pattern.form (direct xs) (WidthScan.valid (old k) .zero))) :
    Row Γ W G (Pattern.form (direct xs) (WidthScan.valid (branch k) .zero)) :=
  by
    rw [widthOn] at l r ⊢
    rw [acceptOn] at p
    have a := Cut.widthFinish ctx (fits k h)
    rw [widthOn,widthOn,widthOn,acceptOn,onParts k xs Cut.staticCell,cellEq] at a
    exact a p l r
end Initial
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
