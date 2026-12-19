import TimeTravelZF.BoundaryTIProgress
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Annotated
open Arithmetic Arithmetic.Program PRLogic PRA.Specialize
open HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula m)} {P : Formula (n+2)}
  {b : Term n} {σ : Fin n → Term m} {h z : Term m}

variable {A : Signed.Formula} {key x : Term m}

def answerContext (A : Signed.Formula) (key x q : Term m) (Δ : List (Formula m)) :=
  Answers.outcome A (rise key) (rise x) (rise q) (.var 0) :: Δ.map Formula.weaken

/-- The reply is a bound number, so its use is confined to this branch. -/
def ask {R : Formula m} (ok : Proof (language k) Δ (Answers.oracle A key x)) (q : Term m)
    (body : Proof (language k) (answerContext A key x q Δ) R.weaken) :
    Proof (language k) Δ R := by
  refine .exElim (.mp (.arithmetic (Answers.resolve A key x q)) ok) ?_
  unfold answerContext Answers.outcome at body
  rw [← Answers.vectorRise] at body
  exact body

theorem riseMore (k : Nat) (b : Term n) (P : Formula (n+2)) (σ : Fin n → Term m) (h : Term m) :
    ((more (language k) (family b P)).subst (put h σ)).weaken =
    (more (language k) (family b P)).subst (put (rise h) (rise ∘ σ)) := by
  unfold Formula.weaken
  rw [← Formula.subst_var ((_ : Formula m).rename Fin.succ),Formula.subst_rename,formulaComp]
  congr 1
  funext i
  rw [← Term.subst_rename,Term.subst_var]
  cases i using Fin.cases <;> rfl

def draw (move : Term m)
    (ok : Proof (language k) Δ (valid k b P σ (.binary Zero.PR.snocCode h move) z)) :
    Proof (language k) Δ ((more (language k) (family b P)).subst (put h σ)) :=
  extend (properSnoc h move) ok

/-- A single oracle request followed by a paid move gives progress.
Both the move and the new record may depend on the answer. -/
def respond (ok : Proof (language k) Δ (Answers.oracle A key x)) (q : Term m)
    (move record : Term (m+1))
    (after : Proof (language k) (answerContext A key x q Δ)
      (valid k b P (rise ∘ σ) (.binary Zero.PR.snocCode (rise h) move) record)) :
    Proof (language k) Δ ((more (language k) (family b P)).subst (put h σ)) := by
  refine ask ok q ?_
  rw [riseMore]
  exact draw move after

end TimeTravelZF.Inaccessible.Induction.Annotated
