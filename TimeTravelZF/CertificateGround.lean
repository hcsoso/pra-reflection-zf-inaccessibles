import TimeTravelZF.EvaluationProof
import TimeTravelZF.CertificateApplication

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


theorem substitution (i : Nat) :
    (Term.numeral (n := 0) i).subst (Fin.elim0 : Fin 0 → Term n) = .numeral i := by
  induction i with
  | zero => exact Term.subst_zero _
  | succ i ih =>
    change (Term.unary .succ _).subst _ = Term.unary .succ _
    rw [Term.subst_unary,ih]

def ground (f : Program 2) (i j : Nat) :
    Proof Δ (.eq (.binary f (.numeral i) (.numeral j))
      (.numeral (f.eval (Stopping.two i j)))) := by
  have h := Specialize.closed (Δ := Δ) (Fin.elim0 : Fin 0 → Term n)
    (evaluationProof f (Stopping.two i j))
  have e : (fun a => Term.numeral (n := n) (Stopping.two i j a)) = slots (.numeral i) (.numeral j) := by
    funext a
    refine Fin.cases ?_ (Fin.cases ?_ (fun b => Fin.elim0 b)) a
    · rfl
    · rfl
  simp only [Formula.subst, Term.subst, substitution, e] at h
  exact h

def fixedSymbol {m : Nat} (f : Program m) :
    Proof Δ (symbolOk (.numeral m) (.numeral (program f))) := by
  have h := ground (Δ := Δ) Symbol.valid (program f) m
  rw [(Symbol.validIff _ _).mpr ⟨f,rfl⟩] at h
  exact h

def appOne (f : Program 1) (h : Proof Δ (expression w x)) :
    Proof Δ (expression w (appCode .one (.numeral (program f)) (cons x .zero))) :=
  applicationOk (fixedSymbol f) (consArgs h (nilArgs w))

def appTwo (f : Program 2) (h : Proof Δ (expression w x)) (g : Proof Δ (expression w y)) :
    Proof Δ (expression w (appCode (.numeral 2) (.numeral (program f)) (cons x (cons y .zero)))) :=
  applicationOk (fixedSymbol f) (consArgs h (consArgs g (nilArgs w)))

end TimeTravelZF.Arithmetic.Certificate.Assembly