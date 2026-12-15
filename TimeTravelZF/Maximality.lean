import TimeTravelZF.NumberTerms

/-!
# The history maximality scheme as an object theory

With h free, M(h) abbreviates legality and the chosen formula D(h). A new history
k must properly extend h and satisfy M(k). A maximal element is an h satisfying M
for which such a k does not exist. We use that formulation directly as an axiom
of U. The final deduction uses two local proof objects and one instance of the scheme.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open PRLogic
variable {n m k : Nat}

namespace PRLogic

theorem Term.subst_var (t : Term n) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | app f xs ih => simp only [subst, ih]

theorem Term.subst_rename (t : Term n) (σ : Fin n → Fin m) (τ : Fin m → Term k) :
    (t.rename σ).subst τ = t.subst (τ ∘ σ) := by
  induction t with
  | var => rfl
  | app f xs ih => simp only [rename, subst, ih]

theorem Formula.subst_var (A : Formula n) : A.subst Term.var = A := by
  induction A with
  | falsum => rfl
  | eq => simp only [subst, Term.subst_var]
  | imp _ _ ih jk | conj _ _ ih jk => simp only [subst, ih, jk]
  | @all a B ih | @ex a B ih =>
    have ids : (Fin.cases (.var 0) (fun i : Fin a ↦ (Term.var i).rename Fin.succ) :
        Fin (a+1) → Term (a+1)) = Term.var := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simp only [subst, ids, ih]

theorem Formula.subst_rename (A : Formula n) (σ : Fin n → Fin m) (τ : Fin m → Term k) :
    (A.rename σ).subst τ = A.subst (τ ∘ σ) := by
  induction A generalizing m k with
  | falsum => rfl
  | eq => simp only [rename, subst, Term.subst_rename]
  | imp _ _ ih jk | conj _ _ ih jk => simp only [rename, subst, ih, jk]
  | @all a B ih | @ex a B ih =>
    have comp :
        (Fin.cases (.var 0) (fun j ↦ (τ j).rename Fin.succ) : Fin (m+1) → Term (k+1)) ∘
          (Fin.cases 0 (fun i ↦ (σ i).succ) : Fin (a+1) → Fin (m+1)) =
        Fin.cases (.var 0) (fun i ↦ ((τ ∘ σ) i).rename Fin.succ) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simp only [rename, subst, ih, comp]

/-- Eliminating the lifted quantifier at the new variable recovers its body literally. -/
theorem Formula.open_fresh (A : Formula (n+1)) :
    (A.rename (Fin.cases 0 (fun i ↦ i.succ.succ))).instantiate (.var 0) = A := by
  have ids :
      (Fin.cases (Term.var 0) Term.var : Fin (n+2) → Term (n+1)) ∘
        (Fin.cases 0 (fun i ↦ i.succ.succ) : Fin (n+1) → Fin (n+2)) = Term.var := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [instantiate, subst_rename, ids, subst_var]

end PRLogic

namespace HistoryInduction

/-- The intended programs recognize legal history codes and proper extensions. -/
structure Language where
  legal : Program 2
  proper : Program 2

structure Family (n : Nat) where
  budgetPred : Term n
  property : Formula (n + 1)

variable (g : Language) (F : Family n)

/-- The context is h followed by the parameters. -/
def member : Formula (n + 1) :=
  .conj (.eq (.binary g.legal (.unary .succ (F.budgetPred.rename Fin.succ)) (.var 0)) .one)
    F.property

/-- The context inside the existential is k, h, then the parameters. The renaming
fixes the history slot of M and skips the old h when accessing the parameters. -/
def more : Formula (n + 1) :=
  .ex (.conj (.eq (.binary g.proper (.var 1) (.var 0)) .one)
    ((member g F).rename (Fin.cases 0 (fun i ↦ i.succ.succ))))

def nonempty : Formula n := .ex (member g F)
def progressive : Formula n := .all (.imp (member g F) (more g F))
def maximal : Formula n := .ex (.conj (member g F) (more g F).neg)

def instanceFor : Formula n := .imp (nonempty g F) (maximal g F)

/-- Proofs in PRA with the arithmetic maximality scheme, with free parameters.
An arithmetic derivation can use additional hypotheses in its context. -/
inductive Proof (L : Language) : {m : Nat} → List (Formula m) → Formula m → Type where
  | arithmetic {m : Nat} {Δ : List (Formula m)} {A : Formula m} :
      PRA.Proof (n := m) Δ A → Proof L Δ A
  | ti {m : Nat} {Δ : List (Formula m)} (D : Family m) : Proof L Δ (instanceFor L D)
  | impIntro {m : Nat} {Δ : List (Formula m)} {A B : Formula m} :
      Proof L (A :: Δ) B → Proof L Δ (.imp A B)
  | mp {m : Nat} {Δ : List (Formula m)} {A B : Formula m} :
      Proof L Δ (.imp A B) → Proof L Δ A → Proof L Δ B
  | allIntro {m : Nat} {Δ : List (Formula m)} {A : Formula (m+1)} :
      Proof L (Δ.map Formula.weaken) A → Proof L Δ (.all A)

/-- The incompatibility between a maximal member and progress is pure predicate logic.
This deduction is already in PRA, without a maximality axiom. -/
def incompatible {Δ : List (Formula n)} :
    PRA.Proof Δ (.imp (progressive g F) (.imp (maximal g F) .falsum)) := by
  refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
  let M := member g F
  let E := more g F
  let Γ := M.conj E.neg :: (maximal g F :: progressive g F :: Δ).map Formula.weaken
  have datum : PRA.Proof Γ (M.conj E.neg) := .logical (.premise .zero)
  have allSteps : PRA.Proof Γ (Formula.all (M.imp E)).weaken :=
    .logical (.premise (.succ (.succ .zero)))
  have step : PRA.Proof Γ (M.imp E) := by
    have h := PRA.Proof.allElim (.var 0) allSteps
    change PRA.Proof Γ (((M.imp E).rename
      (Fin.cases 0 (fun i ↦ i.succ.succ))).instantiate (.var 0)) at h
    rw [Formula.open_fresh] at h
    exact h
  exact .impElim (.conjRight datum) (.impElim step (.conjLeft datum))

/-- Specialize history maximality only to the family used by the local proofs. -/
def refute {Δ : List (Formula n)}
    (initial : Proof g Δ (nonempty g F)) (next : Proof g Δ (progressive g F)) :
    Proof g Δ .falsum :=
  .mp (.mp (.arithmetic (incompatible g F)) next) (.mp (.ti F) initial)

/-- A proof of each local assertion under a purported counterexample gives
the reflected implication in U. The outer application closes the number variables. -/
def reflect {Δ : List (Formula n)} {checked A : Formula n}
    (initial : Proof g (A.neg :: checked :: Δ) (nonempty g F))
    (next : Proof g (A.neg :: checked :: Δ) (progressive g F)) :
    Proof g Δ (.imp checked A) := by
  refine .impIntro (.mp (.arithmetic (PRA.Proof.peirce (B := .falsum))) (.impIntro ?_))
  have falseProof := refute g F initial next
  have explode : PRA.Proof (A.neg :: checked :: Δ) (.imp .falsum A) :=
    .impIntro (.absurd (.logical (.premise .zero)))
  exact .mp (.arithmetic explode) falseProof

end HistoryInduction
end TimeTravelZF.Arithmetic
