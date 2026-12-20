import TimeTravelZF.CertificatePatternSlots

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Pattern
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m r : Nat} {Δ : List (Formula n)} {w x y : Term n}


variable {j : Nat} (ρ : Fin n → Term j)
theorem substCons (x y : Term n) :
    (cons x y).subst ρ = cons (x.subst ρ) (y.subst ρ) := Term.subst_binary _ _ _ _
theorem substNum (d : Nat) : (Term.numeral d).subst ρ = .numeral d := by
  induction d with
  | zero => exact Term.subst_zero ρ
  | succ i ih => exact (Term.subst_unary _ _ _).trans (congrArg (Term.unary .succ) ih)
theorem substArgs (v : Fin r → Term n) :
    (args v).subst ρ = args (fun i => (v i).subst ρ) := by
  induction r with
  | zero => exact Term.subst_zero ρ
  | succ r ih => rw [args,substCons,ih,args]
theorem substExpr (σ : Fin m → Term n) (t : Term m) :
    (expr σ t).subst ρ = expr (fun i => (σ i).subst ρ) t := by
  induction t with
  | var i => rfl
  | app f v ih => simp only [expr,appCode,substCons,substArgs,substNum,Term.subst_one,ih]
def replace (σ : Slots n m) : Slots j m := fun d i => (σ d i).subst ρ
theorem substExtend (σ : Slots n m) : replace ρ (extend σ) = extend (replace ρ σ) := by
  funext d i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [extend,replace,Fin.cases_zero,substCons,Term.subst_zero,substNum]
  · rfl
theorem substForm (σ : Slots n m) (A : Formula m) :
    (form σ A).subst ρ = form (replace ρ σ) A := by
  induction A with
  | falsum => simp only [form,bottom,substCons,Term.subst_zero]
  | eq a b => simp only [form,equals,substCons,Term.subst_one,substExpr]; rfl
  | conj a b l r | imp a b l r =>
    simp only [form,Assembly.conj,arrow,substCons,substNum,l,r]
  | all a ih | ex a ih => simp only [form,substCons,substNum,ih,substExtend]

end TimeTravelZF.Arithmetic.Certificate.Pattern