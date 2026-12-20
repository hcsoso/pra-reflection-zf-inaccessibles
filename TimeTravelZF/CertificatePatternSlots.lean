import TimeTravelZF.CertificatePatternEval

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Pattern
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m r : Nat} {Δ : List (Formula n)} {w x y : Term n}

def plug (σ : Slots n m) (v : Fin r → Term m) : Slots n r :=
  fun d i => expr (σ d) (v i)
def plugOk {σ : Slots n m} (ok : Valid Δ w σ) (v : Fin r → Term m) :
    Valid Δ w (plug σ v) :=
  fun d i => exprProof _ (ok d) (v i)

theorem upSubst {j : Nat} (τ : Fin m → Term j) (d : Nat) (t : Term m) :
    up (t.subst τ) d = t.subst (fun i => up (τ i) d) := by
  induction t with
  | var i => rfl
  | app f v ih =>
    simp only [up,Term.subst,Term.rename] at *
    rw [funext ih]

theorem plugMatches {j : Nat} {ρ : Fin n → Nat} {σ : Slots n m} {τ : Fin m → Term j}
    (ok : Matches ρ σ τ) (v : Fin r → Term m) :
    Matches ρ (plug σ v) (fun i => (v i).subst τ) := by
  intro d i
  rw [upSubst]
  exact exprEval ρ _ _ (ok d) _

def index (j : Nat) (d : Nat) := cons (.zero : Term n) (.numeral (j+d))
def room (h : Proof Δ (lower w (.unary .succ (.numeral r)))) (d : Nat) :
    Proof Δ (lower (width w d) (.unary .succ (.numeral (r+d)))) := by
  match d with
  | 0 => exact h
  | i+1 => exact TreeScan.incBound (room h i)

def indexOk (h : Proof Δ (lower w (.unary .succ (.numeral r)))) (d : Nat) :
    Proof Δ (expression (width w d) (index r d)) :=
  variableOk (room h d)

theorem indexEval (ρ : Fin n → Nat) (j : Fin r) (d : Nat) :
    eval ρ (index j.val d) = term (up (.var j) d) := by
  rw [index,consEval,numeralEval]
  rfl

end TimeTravelZF.Arithmetic.Certificate.Pattern