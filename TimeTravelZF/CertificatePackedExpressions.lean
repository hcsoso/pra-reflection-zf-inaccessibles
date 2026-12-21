import TimeTravelZF.CertificatePackedProject

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000

def expressions (w : Term n) : {m : Nat} → (Fin m → Term n) → Formula n
  | 0, _ => .eq .zero .zero
  | m+1, v => .conj (expression w (v 0)) (expressions w (m := m) (fun i => v i.succ))

theorem freeExpressions (w : Term n) (v : Fin m → Term n) :
    QuantifierFree (expressions w v) := by
  induction m with
  | zero => exact .eq _ _
  | succ m ih => exact .conj (.eq _ _) (ih _)

theorem subExpressions (w : Term n) (v : Fin m → Term n) (u : Fin n → Term j) :
    (expressions w v).subst u = expressions (w.subst u) (fun i => (v i).subst u) := by
  induction m with
  | zero => simp only [expressions,Formula.subst,Term.subst_zero]
  | succ m ih =>
    simp only [expressions,Formula.subst,expression,Term.subst_binary,Term.subst_one,ih]

def collect {w : Term n} (v : Fin m → Term n) (ok : ∀ i, Proof Δ (expression w (v i))) :
    Proof Δ (expressions w v) := by
  induction m with
  | zero => exact .refl _
  | succ m ih => exact .conjIntro (ok 0) (ih _ (fun i => ok i.succ))

def extract {w : Term n} (v : Fin m → Term n) (ok : Proof Δ (expressions w v)) :
    ∀ i, Proof Δ (expression w (v i)) := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih => exact fun i => Fin.cases ok.conjLeft (ih _ ok.conjRight) i

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold