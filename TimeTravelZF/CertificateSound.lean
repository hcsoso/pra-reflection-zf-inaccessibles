import TimeTravelZF.CertificateScan

/-! Recover the precise input proof of an empty-context binder, including
the failure cases when a child is rejected or has the wrong width or context. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan
open PRLogic Program Stopping Coding
open Aux.Replay.Numeric.Internal
variable {m : Nat}

def value (core : Program 2) (p : Nat) := (course (step core)).eval (Fin.cases p Fin.elim0)
def arguments (core : Program 2) (p : Nat) :=
  two p ((table (step core)).eval (Fin.cases p Fin.elim0))

theorem gateValue (x y z : Program m) (ρ : Fin m → Nat) :
    (gate x y z).eval ρ = if x.eval ρ = y.eval ρ then z.eval ρ else 0 := by
  simp only [gate,app₃,app₂,eval_ifZero,eval_sub,Program.eval]
  split <;> split <;> (try split) <;> first | rfl | omega

theorem leftField (x y : Nat) : tailP.eval (Fin.cases (node x y) Fin.elim0) = x := by
  rw [tailP,app₁,eval_leftCode,eval_pred]
  simp [node]

theorem rightField (x y : Nat) : headP.eval (Fin.cases (node x y) Fin.elim0) = y := by
  rw [headP,app₁,eval_rightCode,eval_pred]
  simp [node]

theorem readChild (core : Program 2) (i p : Nat) :
    child.eval (arguments core (node i p)) = value core p := by
  rw [child,app₃,app₁,project,project]
  unfold arguments
  rw [first₂,last₂,rightField]
  exact eval_readTable _ (right_lt_node _ _)

theorem branch (core : Program 2) (i p : Nat) :
    value core (node i p) =
      if i = 4 then promotion.eval (Fin.cases (value core p) Fin.elim0)
      else core.eval (arguments core (node i p)) := by
  change (ifZero.apply₃ tag core (promotion.apply₁ child)).eval
    (arguments core (node i p)) = _
  rw [app₃,eval_ifZero,app₁,readChild,tag,gateValue,app₁,project,eval_constNat,eval_constNat]
  have h : arguments core (node i p) 0 = node i p := rfl
  rw [h,leftField]
  split <;> simp_all

theorem promoteValue (w g a : Nat) :
    promotion.eval (Fin.cases (node w (node g a)) Fin.elim0) =
      if w = 0 then 0 else if g = 0 then node (w-1) (node 0 (node 4 a)) else 0 := by
  unfold promotion
  simp only [app₃,app₂,app₁,eval_ifZero,eval_nodeCode,eval_constNat,
    leftField,rightField,eval_pred]
  rfl

theorem promoteZero : promotion.eval (Fin.cases 0 Fin.elim0) = 0 := by
  have h : tailP.eval (Fin.cases 0 Fin.elim0) = 0 := by
    rw [tailP,app₁,eval_leftCode,eval_pred]
    exact (show (unpair (pair 0 0)).1 = 0 by simp)
  unfold promotion
  rw [app₃,eval_ifZero,h]; simp only [↓reduceIte]
  rfl

theorem checkValue (core : Program 2) (w a p : Nat) :
    (check core).eval (three w a p) = 1 ↔ value core p = node w (node 0 a) := by
  rw [check,gateValue,result,target,app₁,app₂,app₂,project,project,project,
    first₃,second₃,last₃,eval_nodeCode,eval_nodeCode,eval_constNat]
  change (if value core p = node w (node 0 a) then 1 else 0) = 1 ↔ _
  split <;> simp_all

variable {L : HistoryInduction.Language}

def Represents (L : HistoryInduction.Language) (p s : Nat) :=
  ∃ (n : Nat) (Γ : List (Formula n)) (A : Formula n) (h : HistoryInduction.Proof L Γ A),
    p = deduction h ∧ s = sequent Γ A

def CorrectAt (L : HistoryInduction.Language) (core : Program 2) (p : Nat) :=
  value core p = 0 ∨ Represents L p (value core p)

theorem binderSound {core : Program 2} {p : Nat} (h : CorrectAt L core p) :
    CorrectAt L core (node 4 p) := by
  unfold CorrectAt
  rw [branch]; simp only [↓reduceIte]
  rcases h with fail | ⟨n,Γ,A,d,e,r⟩
  · exact .inl (by rw [fail,promoteZero])
  rw [r,sequent,promoteValue]
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    cases Γ with
    | nil =>
      exact .inr ⟨n,[],.all A,.allIntro d,by rw [e]; rfl,by simp [context,sequent,formula]⟩
    | cons B Γ =>
      exact .inl (by simp [context,show node (formula B) (context Γ) ≠ 0 from node_ne_nil _ _])

theorem acceptedProof {core : Program 2} {p : Nat} {A : Formula m}
    (sound : CorrectAt L core p) (h : (check core).eval (three m (formula A) p) = 1) :
    ∃ d : HistoryInduction.Proof L [] A, p = deduction d := by
  have e := (checkValue _ _ _ _).mp h
  rcases sound with fail | ⟨n,Γ,B,d,hp,s⟩
  · exact False.elim (node_ne_nil _ _ (e.symm.trans fail))
  obtain ⟨rfl,t⟩ := splitNode (e.symm.trans s)
  have fields := splitNode t
  cases Γ with
  | nil =>
    have eq := formulaUnique A B fields.2
    subst B
    exact ⟨d,hp⟩
  | cons C Γ => exact False.elim (node_ne_nil _ _ fields.1.symm)

theorem binderIff (core : Program 2) (w a p : Nat) (ok : CorrectAt L core p) :
    (check core).eval (three w (node 4 a) (node 4 p)) = 1 ↔
      (check core).eval (three (w+1) a p) = 1 := by
  rw [checkValue,checkValue,branch]
  simp only [↓reduceIte]
  rcases ok with fail | ⟨n,Γ,A,d,_,h⟩
  · rw [fail,promoteZero]
    simp [node]
  rw [h,sequent,promoteValue]
  cases n with
  | zero =>
    have no := fun e : node 0 (node (context Γ) (formula A)) = node (w+1) (node 0 a) =>
      Nat.zero_ne_add_one w (splitNode e).1
    simp only [↓reduceIte]
    exact iff_of_false (Ne.symm (node_ne_nil _ _)) no
  | succ n =>
    cases Γ with
    | nil =>
      simp only [Nat.succ_ne_zero,context,↓reduceIte,Nat.add_sub_cancel]
      constructor
      · intro e
        obtain ⟨rfl,t⟩ := splitNode e
        rw [(splitNode (splitNode t).2).2]
      · intro e
        obtain ⟨u,t⟩ := splitNode e
        rw [(splitNode t).2,Nat.succ.inj u]
    | cons B Γ =>
      have ne : context (B :: Γ) ≠ 0 := node_ne_nil _ _
      simp only [Nat.succ_ne_zero,ne,↓reduceIte]
      exact iff_of_false (Ne.symm (node_ne_nil _ _)) fun e => ne (splitNode (splitNode e).2).1

theorem soundFromOther (core : Program 2)
    (other : ∀ p, (∀ q, q < p → CorrectAt L core q) →
      (∀ x, p ≠ node 4 x) → CorrectAt L core p) (p : Nat) : CorrectAt L core p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : ∃ x, p = node 4 x
    · obtain ⟨x,rfl⟩ := h
      exact binderSound (ih x (right_lt_node _ _))
    · exact other p ih fun x e => h ⟨x,e⟩

end TimeTravelZF.Arithmetic.Certificate.Scan