import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpen
import TimeTravelZF.CertificateSessionMinimumSeedScannerTupleValid
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 85000
set_option pp.maxSteps 120
namespace Unary
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering
open Script.Counter (block)
def renderArgs := four (rendered (.var (n := 4) 0)) (rendered (.var 1)) (.var 2) (.var 3)
def converted (v : Fin 4 → Term 2) :=
  four (Pattern.expr v (rendered (.var 0))) (Pattern.expr v (rendered (.var 1))) (v 2) (v 3)
theorem convert (v : Fin 4 → Term 2) (x : Term 4) :
    Pattern.expr (converted v) x = Pattern.expr v (x.subst renderArgs) := by
  rw [plugged]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))) j <;> rfl

def shell := Tuple.openCell (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def inside := Tuple.context (.var (n := 4) 0) (.var 1) (.var 2)

theorem shellEq : shell.subst renderArgs =
    Tuple.openCell (rendered (.var 0)) (rendered (.var 1)) (.var 2) (.var 3) := by
  simp only [shell,Tuple.openCell,unaryCell,Stock.cellTerm,tagTerm,joinCode,push,imageOf,
    Term.subst_binary,Term.subst_unary,Pattern.substNum,Term.subst_one,Term.subst_zero]
  rfl

theorem insideEq : inside.subst renderArgs =
    Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2) := by
  simp only [inside,Tuple.context,tagTerm,joinCode,push,imageOf,
    Term.subst_binary,Term.subst_unary,Pattern.substNum]
  rfl

def needAt (v : Fin 4 → Term 2) := Pattern.form (direct (converted v)) (need (.var 0) (.var 1) (.var 2))

variable {v : Fin 4 → Term 2}
def openedAt (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (h : ∀ i, Proof Γ (expression W (v i))) (pos : Row Γ W G (needAt v))
    (child : Row Γ W G (reads (ScannerCode.scanner U) (v 3)
      (Pattern.expr v (Tuple.context (rendered (.var 0)) (rendered (.var 1)) (.var 2))))) :
    Row Γ W G (reads (ScannerCode.scanner U)
      (Pattern.expr v (Tuple.openCell (rendered (.var 0)) (rendered (.var 1)) (.var 2) (.var 3))) (v 2)) := by
  rw [← shellEq,← convert]
  rw [← insideEq,← convert] at child
  exact joinAt ctx u (Pattern.exprProof v h (rendered (.var 0))) (Pattern.exprProof v h (rendered (.var 1)))
    (h 2) (h 3) pos child

def widthOpened (ctx : Proof Γ (envOk W G)) (h : ∀ i, Proof Γ (expression W (v i)))
    (child : Row Γ W G (Pattern.form (direct v) (WidthScan.valid (.var 3) .one))) :
    Row Γ W G (Initial.widthCode
      (Pattern.expr v (Tuple.openCell (rendered (.var 0)) (rendered (.var 1)) (.var 2) (.var 3)))) := by
  rw [← shellEq,← convert]
  exact widthAt ctx (Pattern.exprProof v h (rendered (.var 0))) (Pattern.exprProof v h (rendered (.var 1)))
    (h 2) (h 3) child

end Unary
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
