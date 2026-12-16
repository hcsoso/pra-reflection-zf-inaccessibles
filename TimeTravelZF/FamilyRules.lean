import TimeTravelZF.SelectionWitness

/-! A family of proof trees has one numerical program. Its input is
the matrix code and its parameter count. Each proof rule constructs
the context program needed by its premises. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF Clause Matrix

abbrev Form := Formula → F
abbrev Seq := Formula → Ctx

structure Term (X : Form) where
  p : Program 2
  ok : ∀ A : Formula, ∀ k, p.eval (two A.code k) = formulaCode (X A)

structure ContextP (Γ : Seq) where
  p : Program 2
  ok : ∀ A : Formula, ∀ k, p.eval (two A.code k) = listCode formulaCode (Γ A)

structure Out (a d : Nat) (Γ : Seq) where
  p : Program 2
  ok : ∀ {k : Nat} {A : Formula}, A.Scoped (k+a) →
    Realizes (p.eval (two A.code k)) (k+d) (Γ A)

abbrev Plan (a d : Nat) (Γ : Seq) := ContextP Γ → Out a d Γ

variable {X Y : Form} {Γ Δ : Seq} {a d : Nat}

def atom (x : F) : Term (fun _ => x) := ⟨Quote.form x,fun _ _ => Quote.eval_form _ _⟩

def Term.neg (x : Term X) : Term (fun A => (X A).neg) :=
  ⟨fixed 8 x.p,by intro A k; rw [fixed, app₂, eval_constNat, x.ok, eval_nodeCode, formulaCode]⟩

def Term.ex (x : Term X) : Term (fun A => (X A).ex) :=
  ⟨fixed 10 x.p,by intro A k; rw [fixed, app₂, eval_constNat, x.ok, eval_nodeCode, formulaCode]⟩

def Term.conj (x : Term X) (y : Term Y) : Term (fun A => (X A).conj (Y A)) :=
  ⟨fixed 9 (pairCode.apply₂ x.p y.p),by
    intro A k
    rw [fixed, app₂, eval_constNat, app₂, x.ok, y.ok, eval_pairCode, eval_nodeCode, formulaCode]⟩

def Term.imp (x : Term X) (y : Term Y) : Term (fun A => (X A).imp (Y A)) :=
  (x.conj y.neg).neg

def Term.iff (x : Term X) (y : Term Y) : Term (fun A => (X A).iff (Y A)) :=
  (x.imp y).conj (y.imp x)

def Term.all (x : Term X) : Term (fun A => (X A).all) := x.neg.ex.neg

def nil : ContextP (fun _ => []) := ⟨constNat 2 0,fun _ _ => eval_constNat _ _⟩

def pushP (x : Term X) (g : ContextP Γ) : ContextP (fun A => X A :: Γ A) :=
  ⟨cons x.p g.p,fun A k => cons_ok (x.ok A k) (g.ok A k)⟩

def keep (δ : ContextP Δ) (sub : ∀ A, ∀ Z ∈ Δ A, Z ∈ Γ A)
    (l : Plan a d Δ) : Plan a d Γ := fun g =>
  ⟨weakenP (l δ).p g.p, fun {k A} h => import_ok (g.ok A k) ((l δ).ok h) (sub A)⟩

def clash (x : Term X) (yes : ∀ A, X A ∈ Γ A) (no : ∀ A, (X A).neg ∈ Γ A) :
    Plan a d Γ := fun g =>
  ⟨clashP x.p g.p, fun {k A} _ => clash_ok (x.ok A k) (g.ok A k) (yes A) (no A)⟩

def unpack (x : Term X) (y : Term Y) (h : ∀ A, (X A).conj (Y A) ∈ Γ A)
    (l : Plan a d (fun A => X A :: Y A :: Γ A)) : Plan a d Γ := fun g =>
  let t := l (pushP x (pushP y g))
  ⟨unpackP x.p y.p g.p t.p,fun {k A} sc =>
    unpack_ok (x.ok A k) (y.ok A k) (g.ok A k) (h A) (t.ok sc)⟩

def split (x : Term X) (y : Term Y) (h : ∀ A, ((X A).conj (Y A)).neg ∈ Γ A)
    (l : Plan a d (fun A => (X A).neg :: Γ A))
    (r : Plan a d (fun A => (Y A).neg :: Γ A)) : Plan a d Γ := fun g =>
  let t := l (pushP x.neg g)
  let u := r (pushP y.neg g)
  ⟨Clause.branch x.p y.p g.p t.p u.p,fun {k A} sc =>
    branch_ok (x.ok A k) (y.ok A k) (g.ok A k) (h A) (t.ok sc) (u.ok sc)⟩

def flip (x : Term X) (h : ∀ A, (X A).neg.neg ∈ Γ A)
    (l : Plan a d (fun A => X A :: Γ A)) : Plan a d Γ := fun g =>
  let t := l (pushP x g)
  ⟨flipP x.p g.p t.p, fun {k A} sc =>
    flip_ok (x.ok A k) (g.ok A k) (h A) (t.ok sc) (fun _ m => m)⟩

def witness (x : Term X) (h : ∀ A, (X A).ex ∈ Γ A)
    (lifted : ContextP (fun A => (Γ A).map F.lift))
    (l : Plan a (d+1) (fun A => X A :: (Γ A).map F.lift)) : Plan a d Γ := fun g =>
  let t := l (pushP x lifted)
  ⟨witnessP x.p g.p t.p,fun {k A} sc => witness_ok (x.ok A k) (g.ok A k) (h A) (t.ok sc)⟩

def instantiate (x : Term X) (y : Term Y) (i : Nat) (hi : i < d)
    (e : ∀ A, (X A).inst i = Y A) (h : ∀ A, (X A).ex.neg ∈ Γ A)
    (l : Plan a d (fun A => (Y A).neg :: Γ A)) : Plan a d Γ := fun g =>
  let t := l (pushP y.neg g)
  ⟨openP x.p (constNat 2 i) g.p t.p,by
    intro k A sc
    refine open_ok (x.ok A k) (eval_constNat i _) (g.ok A k) (by omega) (h A) ?_
    rw [e]
    exact t.ok sc⟩

def cut (x : Term X) (fit : ∀ k (A : Formula), A.Scoped (k+a) → (X A).Fits (k+d) 0)
    (l : Plan a d (fun A => X A :: Γ A)) (r : Plan a d (fun A => (X A).neg :: Γ A)) :
    Plan a d Γ := fun g =>
  let t := l (pushP x g)
  let u := r (pushP x.neg g)
  ⟨cutP x.p g.p t.p u.p,fun {k A} sc =>
    cut_ok (x.ok A k) (g.ok A k) (fit k A sc) (t.ok sc) (u.ok sc)⟩

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
