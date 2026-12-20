import TimeTravelZF.CertificateSound
import TimeTravelZF.BoundaryTheoryReflection

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan
open PRLogic Program Stopping Coding
variable {L : HistoryInduction.Language}

theorem wrapSound {core : Program 2} {p : Nat} (ok : CorrectAt L core p) (i : Nat) :
    CorrectAt L core (wrap i p) := by
  induction i with
  | zero => exact ok
  | succ i ih => rw [wrapSucc]; exact binderSound ih

theorem wrapIff {core : Program 2} {p : Nat} (ok : CorrectAt L core p) (i w a : Nat) :
    (check core).eval (three w (wrap i a) (wrap i p)) = 1 ↔
      (check core).eval (three (w+i) a p) = 1 := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [wrapSucc,wrapSucc,binderIff _ _ _ _ (wrapSound ok i),ih,Nat.succ_add]
    rfl

open Inaccessible

def openMatrix (k m : Nat) (T : Signed.Formula) : Formula (m+1) :=
  .imp (Theory.premise k m T) (NumberTerms.formula (Reflection.variables m) T)

theorem reflectionCode (k m : Nat) (T : Signed.Formula) :
    formula (Theory.reflection k m T) = wrap (m+1) (formula (openMatrix k m T)) :=
  closeFormula (openMatrix k m T)

theorem reflectionIff {core : Program 2} {p : Nat} (ok : CorrectAt L core p)
    (k m : Nat) (T : Signed.Formula) :
    (check core).eval (three 0 (formula (Theory.reflection k m T)) (wrap (m+1) p)) = 1 ↔
      (check core).eval (three (m+1) (formula (openMatrix k m T)) p) = 1 := by
  rw [reflectionCode,wrapIff ok,Nat.zero_add]

theorem recoverReflection {core : Program 2} {p : Nat} (ok : CorrectAt L core p)
    (k m : Nat) (T : Signed.Formula)
    (hit : (check core).eval (three (m+1) (formula (openMatrix k m T)) p) = 1) :
    ∃ d : HistoryInduction.Proof L [] (Theory.reflection k m T), wrap (m+1) p = deduction d := by
  obtain ⟨d,rfl⟩ := acceptedProof ok hit
  exact ⟨HistoryInduction.Proof.close (k := m+1) d,(closeDeduction d).symm⟩

end TimeTravelZF.Arithmetic.Certificate.Scan