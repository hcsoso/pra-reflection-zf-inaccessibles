import TimeTravelZF.CertificateSessionMinimumStandard
import TimeTravelZF.CertificateSessionMinimumCandidate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
set_option maxHeartbeats 4000000
open Pattern (eval)

theorem certified (P : Scheme) (R : Program 2) (x p : Nat) {b : Term 2}
    (row : Template.HistoryRow P.language [] (.unary P.width (.var (n := 2) 1))
      (.unary P.context (.var 1)) b)
    (code : R.eval (two x p) = eval (two x p) row.code)
    (render : eval (two x p) b = eval (two x p) (P.witness (.var 0) (.var 1))) :
    (check P R).eval (two x p) = 1 := by
  apply (checkIff P R x p).mpr
  have h := Pattern.Standard.closed row.check (two x p)
  unfold observed expected
  unfold Scan.read seq at h ⊢
  simp only [Term.unary,Pattern.Standard.app,Pattern.consEval] at h ⊢
  rw [render] at h
  refine Eq.trans ?_ h
  apply congrArg
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact (TupleCode.binaryEval _ R (.var 0) (.var 1)).trans code

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
