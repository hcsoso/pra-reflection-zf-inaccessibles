import TimeTravelZF.CertificateEquationRoute

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Unfold
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Base.Equations (given result applyP)
open Coding (node)
variable {n m k : Nat} {Δ : List (Formula n)} {x y z a b w f v : Term n}
variable {i j l : Nat} {p q u : Program 2}

def suffix {a : Term n} {d : Nat} (xs : Fin d → Term n) (i : Fin d)
    (h : Proof Δ (suffixAt a x (Pattern.args xs))) :
    Σ y : Term n, Proof Δ (suffixAt (Nat.repeat (Term.unary .succ) i.val a) x (cons (xs i) y)) := by
  match d with
  | 0 => exact Fin.elim0 i
  | d+1 =>
    cases i using Fin.cases with
    | zero => exact ⟨Pattern.args (fun j : Fin d => xs j.succ),h⟩
    | succ j =>
      rw [Fin.val_succ,← Descent.bumpNext]
      exact suffix (a := .unary .succ a) (fun u : Fin d => xs u.succ) j
        (suffixNext (b := xs 0) h)

def project (xs : Fin m → Term n) (i : Fin m) :
    Proof Δ (.eq (.binary result
      (appCode (.numeral m) (.numeral (program (.proj i))) (Pattern.args xs)) .one) (xs i)) := by
  let v := Pattern.args xs
  let w : Term n := .numeral m
  let f : Term n := .numeral (program (.proj i))
  have e : Nat.repeat (Term.unary .succ) i.val (Term.zero : Term n) = .numeral i.val := by
    generalize i.val = j
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (Term.unary .succ) ih
  obtain ⟨y,h⟩ := suffix xs i (suffixZero (Δ := Δ) v)
  rw [e] at h
  have key := payload (Δ := Δ) 2 i.val w v 1
  have cell := (binaryComp Base.drop _ _ _ key (vector w f v 1)).eqTrans h
  exact finish (j := 1) (skip (by decide : 0 < 1) (hit (tag 2 i.val w v 1) (MP.left cell)))

end TimeTravelZF.Arithmetic.Certificate.Template.Unfold
