import TimeTravelZF.Arithmetic

/-!
# The induction and stopping deductions in PRA

A history is encoded starting at 0 and extended by a binary program. A schedule receives
the positive budget, its parameter and the move index. The variable b in the stopping
axiom represents the budget b+1, so budget zero needs no special convention.

The two inputs to the induction proof are open PRA derivations in one and two variables.
They must eventually be built for the ZF compiler. No assertion about the truth of a
formula in the standard model can be inserted in place of such a derivation.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open PRLogic

namespace PRLogic.Term

variable {n m : Nat}

def binary (f : Program 2) (a b : Term n) : Term n :=
  .app f (Fin.cases a (Fin.cases b Fin.elim0))

@[simp] theorem rename_binary (ρ : Fin n → Fin m) (f : Program 2) (a b : Term n) :
    (binary f a b).rename ρ = binary f (a.rename ρ) (b.rename ρ) := by
  simp only [binary, rename]
  congr
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i <;>
    simp only [Fin.cases_zero, Fin.cases_succ]

@[simp] theorem subst_binary (σ : Fin n → Term m) (f : Program 2) (a b : Term n) :
    (binary f a b).subst σ = binary f (a.subst σ) (b.subst σ) := by
  simp only [binary, subst]
  congr
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i <;>
    simp only [Fin.cases_zero, Fin.cases_succ]

end PRLogic.Term

namespace Stopping
open PRA

variable {n : Nat}

def two (x y : Nat) : Fin 2 → Nat := Fin.cases x (Fin.cases y Fin.elim0)
def three (x y z : Nat) : Fin 3 → Nat := Fin.cases x (two y z)

/-- The arguments are length, budget and parameter, in that order. -/
def history (snoc : Program 2) (f : Program 3) : Program 3 :=
  .recNat (.zero 2) (snoc.apply₂ (.proj 1) (f.apply₃ (.proj 2) (.proj 3) (.proj 0)))

theorem history_zero (snoc : Program 2) (f : Program 3) (N a : Nat) :
    (history snoc f).eval (three 0 N a) = 0 := rfl

theorem history_succ (snoc : Program 2) (f : Program 3) (i N a : Nat) :
    (history snoc f).eval (three (i + 1) N a) =
      snoc.eval (two ((history snoc f).eval (three i N a)) (f.eval (three N a i))) := rfl

/-- The intended interpretation takes the empty history to 0. -/
structure GameCode where
  snoc : Program 2
  legal : Program 2

def GameCode.accepts (g : GameCode) (f : Program 3) (b p i : Term n) : Formula n :=
  let N := Term.unary .succ b
  .eq (.binary g.legal N (.ternary (history g.snoc f) i N p)) .one

/-- One instance of Stop_pr, closed under all number parameters. -/
def stop (g : GameCode) (f : Program 3) : Formula 0 :=
  .all (.all (.ex ((g.accepts f (.var 1) (.var 2) (.var 0)).neg)))

/-- The same arithmetic proof kernel, extended by the stopping scheme. -/
inductive WithStop (g : GameCode) : Formula 0 → Type where
  | pra {A} : Proof [] A → WithStop g A
  | instanceFor (f : Program 3) : WithStop g (stop g f)
  | mp {A B} : WithStop g (.imp A B) → WithStop g A → WithStop g B

structure Data where
  game : GameCode
  contradiction : Program 1
  budgetPred : Program 1
  schedule : Program 3
  invariant : Program 2

namespace Data

def passes (d : Data) (p : Term n) : Formula n := .eq (.unary d.contradiction p) .one

def legalAt (d : Data) (p i : Term n) : Formula n :=
  d.game.accepts d.schedule (.unary d.budgetPred p) p i

def frame (d : Data) (p i : Term n) : Formula n :=
  .imp (d.passes p) (.conj (.eq (.binary d.invariant p i) .one) (d.legalAt p i))

def allFrames (d : Data) : Formula 0 := .all (.all (d.frame (.var 1) (.var 0)))

def consistency (d : Data) : Formula 0 := .all (d.passes (.var 0)).neg

theorem quantifierFree (d : Data) (p i : Term n) : QuantifierFree (d.frame p i) :=
  .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))

/-- Local proof obligations. Their free variables are p and then the fresh stage i. -/
structure Progress (d : Data) where
  start : Proof (n := 1) [] (d.frame (.var 0) .zero)
  step : Proof (n := 2) [] (.imp (d.frame (.var 1) (.var 0))
    (d.frame (.var 1) (.unary .succ (.var 0))))

private theorem casesPos {k : Nat} {α : Type} {a : α} {next : Fin k → α} {i : Fin (k + 1)}
    (h : i ≠ 0) : Fin.cases a next i = next (i.pred h) := by
  refine Fin.cases (fun hx ↦ False.elim (hx rfl)) ?_ i h
  intro j hj
  rfl

/-- Produce the uniform prefix assertion by the quantifier-free induction rule of PRA. -/
def finitePrefixes (d : Data) (localProofs : d.Progress) : Proof [] d.allFrames := by
  refine .allIntro (.induction (d.frame (.var 1) (.var 0)) (d.quantifierFree _ _) ?_ ?_)
  · simpa (disch := decide) [casesPos, frame, passes, legalAt, GameCode.accepts,
      Formula.instantiate, Formula.subst, Term.subst] using localProofs.start
  · simpa (disch := decide) [casesPos, frame, passes, legalAt, GameCode.accepts,
      atSuccessor, Formula.subst, Term.subst] using localProofs.step

/-- Instantiate stopping at the compiler's budget and discharge the purported proof. -/
def eliminate (d : Data) :
    Proof [] (.imp (stop d.game d.schedule) (.imp d.allFrames d.consistency)) := by
  refine .impIntro (.impIntro (.allIntro (.impIntro ?_)))
  let p : Term 1 := .var 0
  let b := Term.unary d.budgetPred p
  let Δ := [d.passes p, d.allFrames.weaken, (stop d.game d.schedule).weaken]
  show Proof Δ .falsum
  have hs : Proof Δ (stop d.game d.schedule).weaken :=
    .logical (.premise (.succ (.succ .zero)))
  have hp : Proof Δ (.all (.ex (d.game.accepts d.schedule
      (.var 1) (.var 2) (.var 0)).neg)) := by
    simpa (disch := decide) [casesPos, stop, GameCode.accepts, Formula.weaken,
      Formula.neg, Formula.instantiate, Formula.rename, Formula.subst, Term.rename,
      Term.subst, p, Fin.cases_zero, Fin.cases_succ] using (Proof.allElim p hs)
  have hb : Proof Δ (.ex (d.legalAt (.var 1) (.var 0)).neg) := by
    simpa (disch := decide) [casesPos, legalAt, GameCode.accepts, Formula.neg,
      Formula.instantiate, Formula.subst, Term.subst, Term.rename, b, p,
      Fin.cases_zero, Fin.cases_succ] using (Proof.allElim b hp)
  refine .exElim hb ?_
  let old : Term 2 := .var 1
  let i : Term 2 := .var 0
  let Γ := (d.legalAt old i).neg :: Δ.map Formula.weaken
  show Proof Γ .falsum
  have no : Proof Γ (d.legalAt old i).neg := .logical (.premise .zero)
  have passed : Proof Γ (d.passes old) := by
    have h : Proof Γ (d.passes p).weaken := .logical (.premise (.succ .zero))
    simpa [passes, Formula.weaken, Formula.rename, Term.rename, old, p] using h
  have yes : Proof Γ d.allFrames.weaken.weaken :=
    .logical (.premise (.succ (.succ .zero)))
  have atProof : Proof Γ (.all (d.frame (.var 2) (.var 0))) := by
    simpa (disch := decide) [casesPos, allFrames, frame, passes, legalAt, GameCode.accepts,
      Formula.weaken, Formula.instantiate, Formula.rename, Formula.subst, Term.rename,
      Term.subst, old, Fin.cases_zero, Fin.cases_succ] using (Proof.allElim old yes)
  have atIndex : Proof Γ (d.frame old i) := by
    simpa (disch := decide) [casesPos, frame, passes, legalAt, GameCode.accepts,
      Formula.instantiate, Formula.subst, Term.subst, old, i,
      Fin.cases_zero, Fin.cases_succ] using (Proof.allElim i atProof)
  exact .impElim no (.conjRight (.impElim atIndex passed))

/-- This proof uses exactly one stopping instance. It remains conditional on the
two concrete arithmetic proof objects in Progress. -/
def consistencyFromProgress (d : Data) (localProofs : d.Progress) :
    WithStop d.game d.consistency :=
  .mp (.mp (.pra d.eliminate) (.instanceFor d.schedule)) (.pra (d.finitePrefixes localProofs))

end Data
end Stopping
end TimeTravelZF.Arithmetic
