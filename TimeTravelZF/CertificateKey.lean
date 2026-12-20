import TimeTravelZF.CertificateLookup

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
variable {n : Nat} {Δ : List (Formula n)} {w a b x y p i : Term n}

def vectorEq {r : Nat} (v : Fin r → Nat) (t : Fin r → Term n)
    (h : ∀ i, Proof Δ (.eq (.numeral (v i)) (t i))) :
    Proof Δ (.eq (.numeral (vector v)) (Pattern.args t)) := by
  match r with
  | 0 => exact .refl _
  | r+1 =>
    exact (nodeNumeral (v 0) _).eqTrans (mapTwo .nodeCode (h 0)
      (vectorEq (r := r) (fun i => v i.succ) (fun i => t i.succ) (fun i => h i.succ)))

def exprEq {m : Nat} (t : Term m) :
    Proof Δ (.eq (.numeral (term t)) (Pattern.expr (fun j => cons .zero (.numeral j.val)) t)) := by
  match t with
  | .var j => exact nodeNumeral 0 j.val
  | @Term.app _ r f v =>
    have r₁ := vectorEq (Δ := Δ) (fun j => term (v j))
      (fun j => Pattern.expr (fun i => cons .zero (.numeral i.val)) (v j)) (fun i => exprEq (v i))
    have r₂ := (nodeNumeral (program f) _).eqTrans (mapTwo .nodeCode (.refl _) r₁)
    have r₃ := (nodeNumeral r _).eqTrans (mapTwo .nodeCode (.refl _) r₂)
    exact (nodeNumeral 1 _).eqTrans (mapTwo .nodeCode (.refl _) r₃)

def keyOk (w : Term n) : Proof Δ (expression (.unary .succ w) (.numeral keyCode)) := by
  refine moveExpr (exprEq (Provenance.key (.var (n := 1) 0))) (Pattern.exprProof _ ?_ _)
  intro j
  refine Fin.cases ?_ (fun i => Fin.elim0 i) j
  exact variableOk (withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w))))

end TimeTravelZF.Arithmetic.Certificate.AnswerCode