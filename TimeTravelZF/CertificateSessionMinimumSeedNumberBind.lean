import TimeTravelZF.CertificateSessionMinimumSeedNumberAtoms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.NumberBind
open PRLogic PRA
variable {n m d k : Nat} {Δ : List (Formula n)}
set_option maxHeartbeats 700000

def close {m n : Nat} : (d : Nat) → Formula (m+d) → (Fin m → Term n) → Formula n
  | 0, A, σ => A.subst σ
  | d+1, A, σ => .all (close (m := m+1) (n := n+1) d (cast (congrArg Formula (Nat.add_right_comm m d 1)) A)
      (Specialize.lift σ))

theorem natural (d : Nat) (A : Formula (m+d)) (σ : Fin m → Term n) (τ : Fin n → Term k) :
    (close d A σ).subst τ = close d A (fun j => (σ j).subst τ) := by
  induction d generalizing m n k with
  | zero => exact Specialize.formulaComp _ _ _
  | succ d ih =>
    rw [close,close,Formula.subst]
    exact congrArg Formula.all ((ih _ _ (Specialize.lift τ)).trans
      (congrArg (close d _) (Specialize.liftComp σ τ)))

def take {d m : Nat} {A : Formula (m+(d+1))} {σ : Fin m → Term n} (x : Term n)
    (h : Proof Δ (close (d+1) A σ)) :
    Proof Δ (close (m := m+1) d (cast (congrArg Formula (Nat.add_right_comm m d 1)) A) (Fin.cases x σ)) := by
  rw [close] at h
  have a := Proof.allElim x h
  have b : (fun i => (Specialize.lift σ i).subst (Fin.cases x Term.var)) = Fin.cases x σ := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change ((σ i).rename Fin.succ).subst (Fin.cases x Term.var) = σ i
      rw [Term.subst_rename]
      exact Term.subst_var _
  rw [Formula.instantiate,natural,b] at a
  exact a

def rise5 (σ : Fin m → Term n) :=
  Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift (Specialize.lift σ))))

def up5 (Δ : List (Formula n)) :=
  ((((Δ.map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken).map Formula.weaken

def liftProof {A : Formula n} (h : Proof Δ A) :
    Proof (Δ.map Formula.weaken) A.weaken := by
  let σ : Fin n → Term (n+1) := fun i => .var i.succ
  have e : Formula.subst σ = Formula.weaken := by
    funext B
    rw [Formula.weaken,← Formula.subst_var (B.rename Fin.succ),Formula.subst_rename]
    rfl
  have t := Specialize.proof σ h
  rw [Specialize.ctx,e] at t
  exact t

end TimeTravelZF.Arithmetic.Certificate.NumberBind
