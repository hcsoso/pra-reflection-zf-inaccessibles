import TimeTravelZF.CertificatePatternFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Pattern
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m r : Nat} {Δ : List (Formula n)} {w x y : Term n}

def up (t : Term r) (d : Nat) := t.rename (fun i => (⟨i.val + d, Nat.add_lt_add_right i.isLt d⟩ : Fin (r+d)))
def Matches (ρ : Fin n → Nat) (σ : Slots n m) (τ : Fin m → Term r) :=
  ∀ d i, eval ρ (σ d i) = term (up (τ i) d)
def lift (τ : Fin m → Term r) : Fin (m+1) → Term (r+1) :=
  Fin.cases (.var 0) (fun i => rise (τ i))

theorem upZero (t : Term r) : up t 0 = t := by
  induction t with
  | var i => rfl
  | app f v ih =>
    change Term.app f (fun i => up (v i) 0) = _
    rw [funext ih]

theorem upNext (t : Term r) (d : Nat) :
    term (up (rise t) d) = term (up t (d+1)) := by
  induction t with
  | var i =>
    simp only [up,rise,Term.rename,term,Fin.val_succ]
    rw [show i.val+1+d = i.val+(d+1) from by omega]
  | app f v ih =>
    simp only [up,rise,Term.rename,term] at *
    rw [funext ih]

theorem extendMatches {ρ : Fin n → Nat} {σ : Slots n m} {τ : Fin m → Term r}
    (h : Matches ρ σ τ) : Matches ρ (extend σ) (lift τ) := by
  intro d i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [extend,lift,Fin.cases_zero,consEval,numeralEval,up,Term.rename,term]
    change node 0 d = node 0 (0+d)
    rw [Nat.zero_add]
  · exact (h (d+1) j).trans (upNext _ d).symm

theorem formEval (ρ : Fin n → Nat) (σ : Slots n m) (τ : Fin m → Term r)
    (ok : Matches ρ σ τ) (A : Formula m) :
    eval ρ (form σ A) = formula (A.subst τ) := by
  induction A generalizing r with
  | falsum => rfl
  | eq a b =>
    have e (i) := (ok 0 i).trans (congrArg term (upZero _))
    rw [form,equals,consEval,consEval,exprEval ρ (σ 0) τ e,exprEval ρ (σ 0) τ e]
    rfl
  | conj a b l right =>
    rw [form,Assembly.conj,consEval,consEval,l σ τ ok,right σ τ ok]
    rfl
  | imp a b l right =>
    rw [form,arrow,consEval,consEval,l σ τ ok,right σ τ ok]
    rfl
  | all a ih | ex a ih =>
    rw [form,consEval,ih (extend σ) (lift τ) (extendMatches ok)]
    rfl

end TimeTravelZF.Arithmetic.Certificate.Pattern