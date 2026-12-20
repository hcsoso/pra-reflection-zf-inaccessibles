import TimeTravelZF.CertificateIntro

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan
open PRLogic Program Stopping Coding
open Aux.Replay.Numeric.Internal

theorem normalForm (other : Program 2) (i p : Nat) (h : i ≠ 4) :
    value (withIntro other) (node i p) =
      if i = 2 then discharge.eval (Fin.cases (value (withIntro other) p) Fin.elim0)
      else other.eval (arguments (withIntro other) (node i p)) := by
  rw [branch]
  simp only [h,↓reduceIte]
  let xs := arguments (withIntro other) (node i p)
  change (ifZero.apply₃ (tagTest 2) other (discharge.apply₁ child)).eval xs = _
  have key : (tagTest 2).eval xs = if i = 2 then 1 else 0 := by
    rw [tagTest,gateValue,app₁,project,eval_constNat,eval_constNat]
    change (if tailP.eval (Fin.cases (node i p) Fin.elim0) = 2 then 1 else 0) = _
    rw [leftField]
  rw [app₃,eval_ifZero,key,app₁,show child.eval xs = _ from readChild (withIntro other) i p]
  split <;> simp_all [xs]

theorem emptyResult (z : Nat)
    (h : (tailP.apply₁ headP).eval (Fin.cases z Fin.elim0) = 0) :
    discharge.eval (Fin.cases z Fin.elim0) = 0 := by
  unfold discharge
  rw [app₃,eval_ifZero,h]
  simp only [↓reduceIte]
  rfl

theorem dischargeZero : discharge.eval (Fin.cases 0 Fin.elim0) = 0 := by
  have l : tailP.eval (Fin.cases 0 Fin.elim0) = 0 := by
    rw [tailP,app₁,eval_leftCode,eval_pred]
    exact (show (unpair (pair 0 0)).1 = 0 by simp)
  have r : headP.eval (Fin.cases 0 Fin.elim0) = 0 := by
    rw [headP,app₁,eval_rightCode,eval_pred]
    exact (show (unpair (pair 0 0)).2 = 0 by simp)
  apply emptyResult
  rw [app₁,r,l]

theorem dischargeNil (w a : Nat) :
    discharge.eval (Fin.cases (node w (node 0 a)) Fin.elim0) = 0 := by
  apply emptyResult
  rw [app₁,rightField,leftField]

theorem dischargeCons (w a g b : Nat) :
    discharge.eval (Fin.cases (node w (node (node a g) b)) Fin.elim0) =
      node w (node g (node 3 (node a b))) := by
  unfold discharge
  simp only [app₃,eval_ifZero,app₁,app₂,eval_nodeCode,eval_constNat,leftField,rightField,
    show node a g ≠ 0 from node_ne_nil _ _,↓reduceIte]

variable {L : HistoryInduction.Language} {other : Program 2}

theorem introSound {p : Nat} (h : CorrectAt L (withIntro other) p) :
    CorrectAt L (withIntro other) (node 2 p) := by
  unfold CorrectAt
  rw [normalForm _ _ _ (by decide)]
  simp only [↓reduceIte]
  rcases h with fail | ⟨n,Γ,B,d,e,r⟩
  · exact .inl (by rw [fail,dischargeZero])
  rw [r,sequent]
  cases Γ with
  | nil => exact .inl (dischargeNil _ _)
  | cons A Γ =>
    refine .inr ⟨n,Γ,.imp A B,.impIntro d,by rw [e]; rfl,?_⟩
    exact dischargeCons _ _ _ _

theorem contextUnique {n : Nat} (Γ Δ : List (Formula n)) (e : context Γ = context Δ) :
    Γ = Δ := by
  induction Γ generalizing Δ with
  | nil =>
    cases Δ with
    | nil => rfl
    | cons => exact False.elim (node_ne_nil _ _ e.symm)
  | cons A Γ ih =>
    cases Δ with
    | nil => exact False.elim (node_ne_nil _ _ e)
    | cons B Δ =>
      have h := splitNode e
      rw [formulaUnique _ _ h.1,ih Δ h.2]

theorem sequentProof {n : Nat} {Γ : List (Formula n)} {B : Formula n} {p : Nat}
    (sound : CorrectAt L (withIntro other) p)
    (h : value (withIntro other) p = sequent Γ B) :
    ∃ d : HistoryInduction.Proof L Γ B, p = deduction d := by
  rcases sound with fail | ⟨m,Δ,A,d,e,r⟩
  · exact False.elim (node_ne_nil _ _ (h.symm.trans fail))
  obtain ⟨rfl,x⟩ := splitNode (h.symm.trans r)
  obtain ⟨u,v⟩ := splitNode x
  have h₁ := contextUnique _ _ u
  have h₂ := formulaUnique _ _ v
  subst Δ A
  exact ⟨d,e⟩

end TimeTravelZF.Arithmetic.Certificate.Scan