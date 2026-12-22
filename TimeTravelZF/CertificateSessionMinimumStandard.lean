import TimeTravelZF.CertificatePatternTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Pattern.Standard
open PRLogic PRA
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs
variable {n m r : Nat} {Δ : List (Formula n)} {A : Formula n}

theorem packed (ρ : Fin n → Nat) (v : Fin r → Program n) :
    (Test.pack v).eval ρ = fun i => (v i).eval ρ := by
  induction r with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    rw [Test.pack, Arguments.eval, ih]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem app (ρ : Fin n → Nat) (f : Program r) (v : Fin r → Term n) :
    eval ρ (.app f v) = f.eval (fun i => eval ρ (v i)) := by
  unfold eval
  rw [Test.term, Program.eval, packed]

theorem rename (ρ : Fin m → Nat) (σ : Fin n → Fin m) (x : Term n) :
    eval ρ (x.rename σ) = eval (fun i => ρ (σ i)) x := by
  induction x with
  | var => rfl
  | app f v ih => simp only [Term.rename, app, ih]

theorem subst (ρ : Fin m → Nat) (σ : Fin n → Term m) (x : Term n) :
    eval ρ (x.subst σ) = eval (fun i => eval ρ (σ i)) x := by
  induction x with
  | var => rfl
  | app f v ih => simp only [Term.subst, app, ih]

def holds : {n : Nat} → (Fin n → Nat) → Formula n → Prop
  | _, _, .falsum => False
  | _, ρ, .eq x y => eval ρ x = eval ρ y
  | _, ρ, .imp A B => holds ρ A → holds ρ B
  | _, ρ, .conj A B => holds ρ A ∧ holds ρ B
  | _, ρ, .all A => ∀ x : Nat, holds (Fin.cases x ρ) A
  | _, ρ, .ex A => ∃ x : Nat, holds (Fin.cases x ρ) A

theorem formRename (ρ : Fin m → Nat) (σ : Fin n → Fin m) (B : Formula n) :
    holds ρ (B.rename σ) ↔ holds (fun i => ρ (σ i)) B := by
  induction B generalizing m with
  | falsum => rfl
  | eq => simp only [Formula.rename, holds, rename]
  | imp _ _ ih jh | conj _ _ ih jh => simp only [Formula.rename, holds, ih, jh]
  | all _ ih | ex _ ih =>
    simp only [Formula.rename, holds, ih]
    first | apply forall_congr' | apply exists_congr
    intro x
    apply Iff.of_eq
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem formSubst (ρ : Fin m → Nat) (σ : Fin n → Term m) (B : Formula n) :
    holds ρ (B.subst σ) ↔ holds (fun i => eval ρ (σ i)) B := by
  induction B generalizing m with
  | falsum => rfl
  | eq => simp only [Formula.subst, holds, subst]
  | imp _ _ ih jh | conj _ _ ih jh => simp only [Formula.subst, holds, ih, jh]
  | all _ ih | ex _ ih =>
    simp only [Formula.subst, holds, ih]
    first | apply forall_congr' | apply exists_congr
    intro x
    apply Iff.of_eq
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact rename (Fin.cases x ρ) Fin.succ (σ j)

theorem inst (ρ : Fin n → Nat) (B : Formula (n+1)) (x : Term n) :
    holds ρ (B.instantiate x) ↔ holds (Fin.cases (eval ρ x) ρ) B := by
  rw [Formula.instantiate, formSubst]
  apply Iff.of_eq
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

def sat (ρ : Fin n → Nat) (Γ : List (Formula n)) := ∀ B ∈ Γ, holds ρ B

theorem add {ρ : Fin n → Nat} (h : sat ρ Δ) (a : holds ρ A) : sat ρ (A :: Δ) := by
  intro B b
  rcases List.mem_cons.mp b with rfl | b
  · exact a
  · exact h B b

theorem lift {ρ : Fin n → Nat} (h : sat ρ Δ) (x : Nat) :
    sat (Fin.cases x ρ) (Δ.map Formula.weaken) := by
  intro B b
  obtain ⟨C,c,rfl⟩ := List.mem_map.mp b
  exact (formRename _ _ _).mpr (h C c)

theorem argsEvalAt (ρ : Fin n → Nat) (xs : Fin m → Term n) {r : Nat} (gs : Arguments m r) :
    gs.eval (fun i => eval ρ (xs i)) = fun i => eval ρ (argumentTerms xs gs i) := by
  match gs with
  | .nil => funext i; exact Fin.elim0 i
  | .cons f fs =>
    have ih := argsEvalAt ρ xs fs
    rw [Arguments.eval, ih]
    funext i
    exact Fin.cases (app ρ f xs).symm (fun _ => rfl) i

theorem equation (e : Equation A) (ρ : Fin n → Nat) : holds ρ A := by
  cases e with
  | zero xs => rfl
  | proj i xs => rw [holds, app]; rfl
  | comp f gs xs => rw [holds, app, app, Program.eval, argsEvalAt]
  | recZero b s xs => rw [holds, app, app]; rfl
  | recSucc b s xs t =>
    rw [holds, app, app, Program.eval]
    apply congrArg (Program.eval s)
    funext i
    refine Fin.cases rfl (Fin.cases ?_ (fun _ => rfl)) i
    exact (app ρ (.recNat b s) (Fin.cases t xs)).symm

theorem prem (j : Position Δ A) (ρ : Fin n → Nat) (h : sat ρ Δ) : holds ρ A := by
  induction j with
  | zero => exact h _ List.mem_cons_self
  | succ _ ih => exact ih (fun B b => h B (List.mem_cons_of_mem _ b))

theorem logical (d : Derivation Δ A) (ρ : Fin n → Nat) (h : sat ρ Δ) : holds ρ A := by
  induction d with
  | premise j => exact prem j ρ h
  | impIntro _ ih => exact fun a => ih ρ (add h a)
  | impElim _ _ ih jh => exact ih ρ h (jh ρ h)
  | conjLeft _ ih => exact (ih ρ h).1
  | conjRight _ ih => exact (ih ρ h).2
  | allIntro _ ih => exact fun x => ih _ (lift h x)
  | allElim t _ ih => exact (inst _ _ _).mpr (ih ρ h (eval ρ t))
  | exElim _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih ρ h
    exact (formRename (Fin.cases x ρ) Fin.succ _).mp (jh _ (add (lift h x) hx))

theorem sound (d : Proof Δ A) (ρ : Fin n → Nat) (h : sat ρ Δ) : holds ρ A := by
  induction d with
  | logical e => exact logical e ρ h
  | equation e => exact equation e ρ
  | impIntro _ ih => exact fun a => ih ρ (add h a)
  | impElim _ _ ih jh => exact ih ρ h (jh ρ h)
  | absurd _ ih => exact False.elim (ih ρ h)
  | peirce => exact fun f => Classical.byContradiction fun g => g (f (fun a => False.elim (g a)))
  | conjIntro _ _ ih jh => exact ⟨ih ρ h, jh ρ h⟩
  | conjLeft _ ih => exact (ih ρ h).1
  | conjRight _ ih => exact (ih ρ h).2
  | allIntro _ ih => exact fun x => ih _ (lift h x)
  | allElim t _ ih => exact (inst _ _ _).mpr (ih ρ h (eval ρ t))
  | exIntro t _ ih => exact ⟨eval ρ t, (inst _ _ _).mp (ih ρ h)⟩
  | exElim _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih ρ h
    exact (formRename (Fin.cases x ρ) Fin.succ _).mp (jh _ (add (lift h x) hx))
  | refl => exact Eq.refl _
  | replace B _ _ ih jh =>
    have e := ih ρ h
    rw [holds] at e
    rw [inst, ← e, ← inst]
    exact jh ρ h
  | succNotZero x => exact Nat.succ_ne_zero (eval ρ x)
  | succInj x y => exact @Nat.succ.inj (eval ρ x) (eval ρ y)
  | induction B _ _ _ ih jh =>
    intro x
    induction x with
    | zero => exact (inst _ _ _).mp (ih ρ h)
    | succ x prev =>
      have step := jh _ (lift h x) prev
      rw [atSuccessor, formSubst] at step
      refine Eq.mp (congrArg (fun σ => holds σ B) ?_) step
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

theorem closed {x y : Term n} (d : Proof [] (.eq x y)) (ρ : Fin n → Nat) :
    eval ρ x = eval ρ y :=
  sound d ρ (fun _ h => nomatch h)

end TimeTravelZF.Arithmetic.Certificate.Pattern.Standard
