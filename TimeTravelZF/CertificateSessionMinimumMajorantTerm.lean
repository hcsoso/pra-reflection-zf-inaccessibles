import TimeTravelZF.CertificateSessionMinimumMajorantRaw
import TimeTravelZF.CertificatePolicyApps
import TimeTravelZF.CertificatePolicyEvaluation

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant.Raw
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs
variable {n m k b z : Nat} {Δ : List (Formula n)}
variable {f : Program k} {xs : Fin k → Term m} {σ : Fin m → Term n} {c : Bound}

def layer := header.after (twice.after appCost)
def pre (c : Bound) := (appCost.after c).sup tree
def step (c : Bound) := InputsAt.replaceCost.after (layer.after (pre c))

structure Entry (b : Nat) (Δ : List (Formula n)) (σ : Fin m → Term n) : Prop where
  tag : 18 ≤ b
  vars : n+1 ≤ b
  length : m ≤ b
  ctx : context Δ ≤ b
  args : ∀ i, term (σ i) ≤ b

namespace Entry
variable (h : Entry b Δ σ)
include h

theorem weaken (le : b ≤ z) : Entry z Δ σ where
  tag := Nat.le_trans h.tag le
  vars := Nat.le_trans h.vars le
  length := Nat.le_trans h.length le
  ctx := Nat.le_trans h.ctx le
  args i := Nat.le_trans (h.args i) le

theorem call (hc : controls CompileTerm.compiler c) {t : Term m} (l : term t ≤ b) :
    term (.app (Test.term t) σ) ≤ (pre c).run b := by
  have pc : program (Test.term t) ≤ c.run b := by
    rw [← CompileTerm.exactCode]
    exact hc _ _ (fun i => Fin.cases l (fun j => Fin.elim0 j) i)
  have u := h.weaken (c.grow b)
  exact Nat.le_trans (app u.length (Nat.le_trans (by decide : 1 ≤ 18) u.tag) pc u.args)
    (InputsAt.boundL (appCost.after c) tree b)

theorem direct {f : Program k} {x : Term n} {ts : Fin k → Term n} (j : Nat) (hj : j ≤ 18)
    (hx : term x ≤ b) (ht : ∀ i, term (ts i) ≤ b)
    (hf : program f ≤ b) (hk : k ≤ b) :
    annotated Δ (.eq x (.app f ts)) 8 j ≤ layer.run b := by
  have one := Nat.le_trans (by decide : 1 ≤ 18) h.tag
  have l := h.weaken ((twice.after appCost).grow b)
  exact annotatedBound (A := .eq x (.app f ts)) (Δ := Δ)
    (Nat.le_trans (Nat.le_succ _) l.vars) l.ctx
    (Raw.eq (Nat.le_trans one (appCost.grow b)) (Nat.le_trans hx (appCost.grow b))
      (app hk one hf ht)) (Nat.le_trans (by decide : 8 ≤ 18) l.tag) (Nat.le_trans hj l.tag)

theorem variableAt (hc : controls CompileTerm.compiler c) (i : Fin m)
    (l : term (.var i) ≤ b) :
    arithmetic (Test.termEq (Δ := Δ) σ (.var i)) ≤ (step c).run b := by
  have j := h.weaken ((pre c).grow b)
  have k := j.weaken (appCost.grow _)
  have v := h.call hc l
  have le := k.weaken (twice.grow _)
  exact Nat.le_trans
    (annotatedBound (A := .eq (.app (.proj i) σ) (σ i)) (Δ := Δ) (j := 8) (u := 1)
      (Nat.le_trans (Nat.le_succ _) le.vars) le.ctx
      (Raw.eq (Nat.le_trans (by decide : 1 ≤ 18) k.tag) (Nat.le_trans v (appCost.grow _))
        (k.args i)) (Nat.le_trans (by decide : 8 ≤ 18) le.tag) (Nat.le_trans (by decide : 1 ≤ 18) le.tag))
    (InputsAt.replaceCost.grow _)

theorem branch (hc : controls CompileTerm.compiler c) (l : term (.app f xs) ≤ b)
    (q : ∀ i, Proof Δ (.eq (argumentTerms σ (Test.pack (fun j => Test.term (xs j))) i)
      ((xs i).subst σ))) (hq : ∀ i, arithmetic (q i) ≤ b) :
    arithmetic (Proof.replaceArgs (f := f) (xs := argumentTerms σ (Test.pack (fun j => Test.term (xs j))))
      (ys := fun i => (xs i).subst σ) (.equation (.comp _ _ σ)) q) ≤ (step c).run b := by
  have l₀ := h.call hc l
  rw [term] at l
  have l₁ := Nat.le_trans (Nat.le_of_lt right) l
  have l₂ := Nat.le_trans (Nat.le_of_lt right) l₁
  have l₃ := Nat.le_trans (Nat.le_of_lt right) l₂
  have le : ∀ i, term (xs i) ≤ b := fun i =>
    Nat.le_trans (Nat.le_of_lt (component (fun j => term (xs j)) i)) l₃
  have j := h.weaken ((pre c).grow b)
  have u : InputsAt ((pre c).run b) Δ (.app (Test.term (.app f xs)) σ) f
      (argumentTerms σ (Test.pack (fun j => Test.term (xs j)))) (fun i => (xs i).subst σ) := by
    refine ⟨j.tag,j.vars,Nat.le_trans (Nat.le_trans (Nat.le_of_lt left) l₁) ((pre c).grow b),
      j.ctx,l₀,Nat.le_trans (Nat.le_trans (Nat.le_of_lt left) l₂) ((pre c).grow b),?_,?_⟩
    · intro i
      rw [Test.unpack]
      exact h.call hc (le i)
    · intro i
      exact Nat.le_trans ((Raw.subst (xs i) h.args).le (le i)) (InputsAt.boundR _ _ _)
  have u' := u.weaken (layer.grow _)
  exact u'.replace (j.direct 2 (by decide) u.start u.first u.head u.length)
    (fun i => Nat.le_trans (hq i) ((layer.after (pre c)).grow b))


theorem size (hc : controls CompileTerm.compiler c) (t : Term m) (lt : term t ≤ b) :
    arithmetic (Test.termEq (Δ := Δ) σ t) ≤ (step c).iter (term t) b := by
  induction t with
  | var i =>
    exact Nat.le_trans (h.variableAt hc i lt) ((step c).iterLe (Nat.succ_le_of_lt (Nat.zero_lt_succ _)) b)
  | @app k f xs ih =>
    let r := (term (Term.app f xs)).pred
    have les (i : Fin k) : term (xs i) ≤ r := by
      unfold r
      rw [term]
      have u := component (fun j => term (xs j)) i
      exact Nat.le_pred_of_lt (Nat.lt_trans u (Nat.lt_trans right (Nat.lt_trans right right)))
    have pos : term (Term.app f xs) = r.succ := rfl
    let v := (step c).iter r b
    have le : b ≤ v := (step c).iterGrow r b
    have child (i : Fin k) : arithmetic (Test.termEq (Δ := Δ) σ (xs i)) ≤ v :=
      Nat.le_trans (ih i (Nat.le_trans (les i) (Nat.le_trans (Nat.pred_le _) lt)))
        ((step c).iterLe (les i) _)
    rw [Test.termEq]
    rw [pos,Bound.iter]
    refine (h.weaken le).branch hc (Nat.le_trans lt le) _ ?_
    intro i
    refine Nat.le_trans (Nat.le_of_eq ?_) (child i)
    exact cast (congrArg (fun z => Formula.eq z ((xs i).subst σ))
      (Test.unpack σ (fun j => Test.term (xs j)) i)) _ _

theorem bounded (hc : controls CompileTerm.compiler c) (t : Term m) (lt : term t ≤ b) :
    arithmetic (Test.termEq (Δ := Δ) σ t) ≤ ((step c).repeatAt .same .same).run b :=
  Nat.le_trans (h.size hc t lt) ((step c).iterLe lt b)

end Entry

theorem rawCast {A B : Formula n} (e : A = B) (p : ArithmeticRow Δ B)
    (u : ArithmeticRow Δ A = ArithmeticRow Δ B) (v : Proof Δ A = Proof Δ B) :
    (u.mpr p).raw = v.mpr p.raw := by cases e; rfl

theorem evaluateRaw (ne : m ≠ 3) (σ : Fin m → Term n) (t : Term m) :
    (ArithmeticRow.evaluate (Δ := Δ) ne σ t).raw = Test.termEq σ t := by
  induction t with
  | var i => rfl
  | app f xs ih =>
    rw [ArithmeticRow.evaluate, Test.termEq]
    unfold ArithmeticRow.arguments
    dsimp only
    apply congrArg (Proof.replaceArgs _)
    funext i
    rw [rawCast (congrArg (fun z => Formula.eq z ((xs i).subst σ))
      (Test.unpack σ (fun j => Test.term (xs j)) i)) _ _ (congrArg (Proof Δ)
      (congrArg (fun z => Formula.eq z ((xs i).subst σ)) (Test.unpack σ (fun j => Test.term (xs j)) i)))]
    rw [ih]

theorem evalRaw (σ : Fin 2 → Term n) (t : Term 2) :
    (ArithmeticRow.evalTerm (Δ := Δ) σ t).raw = Test.termEq σ t := by
  induction t with
  | var i => rfl
  | app f xs ih =>
    rw [ArithmeticRow.evalTerm, Test.termEq]
    dsimp only
    apply congrArg (Proof.replaceArgs _)
    funext i
    rw [rawCast (congrArg (fun z => Formula.eq z ((xs i).subst σ))
      (Test.unpack σ (fun j => Test.term (xs j)) i)) _ _ (congrArg (Proof Δ)
      (congrArg (fun z => Formula.eq z ((xs i).subst σ)) (Test.unpack σ (fun j => Test.term (xs j)) i)))]
    rw [ih]

end TimeTravelZF.Arithmetic.Certificate.Majorant.Raw
