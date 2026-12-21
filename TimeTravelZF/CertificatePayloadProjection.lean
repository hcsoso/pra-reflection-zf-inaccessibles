import TimeTravelZF.CertificateArchiveResume
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure
open Program PRLogic PRA PRA.Specialize
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan TreeScan.Travel Answers
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
set_option maxHeartbeats 1800000


def project0 (gt : 3 < slot.arity) (x y : Term n) :
    Procedure slot Δ (.eq x (fst (Travel.pair x y))) :=
  by
    have h := fixed (slot := slot) (Γ := Δ) (Fin.cases x (Fin.cases y Fin.elim0))
      (pairFields.left (.var (n := 2) 0) (.var 1)).symmEq
      (Nat.lt_of_le_of_lt (by decide) gt)
    simp only [Formula.subst,Term.subst_unary,Term.subst_binary] at h
    exact h

def project1 (gt : 3 < slot.arity) (x y : Term n) :
    Procedure slot Δ (.eq y (snd (Travel.pair x y))) :=
  by
    have h := fixed (slot := slot) (Γ := Δ) (Fin.cases x (Fin.cases y Fin.elim0))
      (pairFields.right (.var (n := 2) 0) (.var 1)).symmEq
      (Nat.lt_of_le_of_lt (by decide) gt)
    simp only [Formula.subst,Term.subst_unary,Term.subst_binary] at h
    exact h

/-- Lift the numerical projection argument to marked deductions.
Only the two pair identities use imported arithmetic proofs. -/
def payloadProjection (gt : 3 < slot.arity) (xs : List (Term n)) {j d : Nat} (inScope : j < xs.length) (fits : j < d) :
    Procedure slot Δ (.eq (xs.getD j .zero) ((Answers.vector d (pack xs)).getD j .zero)) := by
  match xs, j, d with
  | [], _, _ => exact False.elim (Nat.not_lt_zero _ inScope)
  | _, _, 0 => exact False.elim (Nat.not_lt_zero _ fits)
  | a :: xs, 0, d+1 => exact project0 gt a (pack xs)
  | a :: xs, j+1, d+1 =>
    have tail := payloadProjection gt xs (Nat.lt_of_succ_lt_succ inScope) (Nat.lt_of_succ_lt_succ fits)
    let t := (Answers.vector d (.var (n := n+1) 0)).getD j .zero
    have eq (v : Term n) : t.subst (Fin.cases v Term.var) = (Answers.vector d v).getD j .zero := by
      have h := substVector (Fin.cases v Term.var) d (.var 0)
      change _ = Answers.vector d v at h
      rw [← h]
      unfold t List.getD
      rw [List.getElem?_map]
      cases (Answers.vector d (.var (n := n+1) 0))[j]? <;> simp
    let C := Formula.eq (rise (xs.getD j .zero)) t
    have inst (v : Term n) : C.instantiate v = .eq (xs.getD j .zero) ((Answers.vector d v).getD j .zero) := by
      rw [Formula.instantiate,Formula.subst,dropRise,eq]
    rw [← inst] at tail
    change Procedure slot Δ (.eq (xs.getD j .zero) ((Answers.vector d (snd (Travel.pair a (pack xs)))).getD j .zero))
    rw [← inst]
    exact changeAt gt C (project1 gt a (pack xs)) tail
termination_by structural xs

end TimeTravelZF.Arithmetic.Certificate.Parameter.Procedure