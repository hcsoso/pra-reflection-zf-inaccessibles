import TimeTravelZF.CertificateAlignMarked

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Alignment
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

theorem plugExpr (σ : Slots n m) (f : Fin j → Term m) (t : Term j) :
    Pattern.expr (Pattern.plug σ f 0) t = Pattern.expr (σ 0) (t.subst f) := by
  induction t with
  | var => rfl
  | app p xs ih => simp only [Term.subst,Pattern.expr,ih]

theorem plugUp (σ : Slots n m) (f : Fin j → Term m) :
    extend (Pattern.plug σ f) = Pattern.plug (extend σ)
      (Fin.cases (.var 0) (fun i => (f i).rename Fin.succ)) := by
  funext d i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (Standard.underExpr σ d (f i)).symm

theorem plugForm (σ : Slots n m) (f : Fin j → Term m) (A : Formula j) :
    Pattern.form (Pattern.plug σ f) A = Pattern.form σ (A.subst f) := by
  induction A generalizing m with
  | falsum => rfl
  | eq x y => exact congr (congrArg equals (plugExpr σ f x)) (plugExpr σ f y)
  | imp a b l r => exact congr (congrArg arrow (l σ f)) (r σ f)
  | conj a b l r => exact congr (congrArg Assembly.conj (l σ f)) (r σ f)
  | all a ih =>
    change bind (Pattern.form (extend (Pattern.plug σ f)) a) = _
    rw [plugUp]
    exact congrArg bind (ih _ _)
  | ex a ih =>
    change Maximal.existsCode (Pattern.form (extend (Pattern.plug σ f)) a) = _
    rw [plugUp]
    exact congrArg Maximal.existsCode (ih _ _)

def specializePlain (v : Admissible Δ σ w) (f : Fin j → Term m) (A : Formula j) :
    Proof Δ (.eq (Pattern.form σ (A.subst f))
      (Pattern.form (direct (fun i => Pattern.expr (σ 0) (f i))) A)) := by
  rw [← plugForm]
  exact flatten (v.plug f) A

end TimeTravelZF.Arithmetic.Certificate.Template.Alignment
