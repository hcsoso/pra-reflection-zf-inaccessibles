import TimeTravelZF.CertificateFuelPrice

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Pattern
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m r : Nat} {Δ : List (Formula n)} {w x y : Term n}

/-! Insert variable term codes in a fixed arithmetic expression. -/

def eval (ρ : Fin n → Nat) (x : Term n) := (Test.term x).eval ρ
theorem numeralEval (ρ : Fin n → Nat) (i : Nat) : eval ρ (.numeral i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih
theorem consEval (ρ : Fin n → Nat) (x y : Term n) :
    eval ρ (cons x y) = node (eval ρ x) (eval ρ y) :=
  eval_nodeCode _ _

def args : {r : Nat} → (Fin r → Term n) → Term n
  | 0, _ => .zero
  | _+1, v => cons (v 0) (args (fun i => v i.succ))

def argsProof {r : Nat} (v : Fin r → Term n) (h : ∀ i, Proof Δ (expression w (v i))) :
    Proof Δ (argsOk w (args v) (.numeral r)) := by
  match r with
  | 0 => exact nilArgs w
  | _+1 => exact consArgs (h 0) (argsProof (fun i => v i.succ) (fun i => h i.succ))

theorem argsEval (ρ : Fin n → Nat) (v : Fin r → Term n) :
    eval ρ (args v) = vector (fun i => eval ρ (v i)) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [args,consEval,vector,ih]

def expr (σ : Fin m → Term n) : Term m → Term n
  | .var i => σ i
  | @Term.app _ q f v => appCode (.numeral q) (.numeral (program f)) (args (fun i => expr σ (v i)))

def exprProof (σ : Fin m → Term n) (ok : ∀ i, Proof Δ (expression w (σ i))) (t : Term m) :
    Proof Δ (expression w (expr σ t)) := by
  match t with
  | .var i => exact ok i
  | .app f v => exact applicationOk (fixedSymbol f) (argsProof (fun i => expr σ (v i)) (fun i => exprProof σ ok (v i)))

theorem exprEval (ρ : Fin n → Nat) (σ : Fin m → Term n) (τ : Fin m → Term r)
    (ok : ∀ i, eval ρ (σ i) = term (τ i)) (t : Term m) :
    eval ρ (expr σ t) = term (t.subst τ) := by
  induction t with
  | var i => exact ok i
  | @app q f v ih =>
    simp only [expr,appCode,consEval,numeralEval,argsEval,ih,Term.subst,term]
    rfl

end TimeTravelZF.Arithmetic.Certificate.Pattern