import TimeTravelZF.BoundaryTIReply
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Annotated
open Arithmetic Arithmetic.Program PRLogic PRA.Specialize
open HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m k : Nat} {Δ : List (Formula m)} {P : Formula (n+2)}
  {b : Term n} {σ : Fin n → Term m} {h z : Term m}

open Deduction
def opening {Δ : List (Formula n)} (k : Nat) (b : Term n) (P : Formula (n+2)) (z : Term n)
    (initial : Proof (language k) Δ (P.subst (put z (put (Permanent.tape k .zero) Term.var)))) :
    Proof (language k) Δ (nonempty (language k) (family b P)) := by
  refine beginAt (h := Permanent.tape k .zero) (z := z) (.pair (.arithmetic ?_) initial)
  rw [Term.subst_var]
  exact .conjLeft (Countdown.seed k b)

def localReflection {A : Signed.Formula} (scope : A.arity ≤ n)
    (b : Term (n+1)) (P : Formula (n+3)) (z : Term (n+1))
    (initial : Proof (language k) [Denial.root k n A]
      (P.subst (put z (put (Permanent.tape k .zero) Term.var))))
    (step : Proof (language k) (source k b P [Denial.root k n A]) (goal k b P)) :
    Proof (language k) [] (Theory.reflection k n A) :=
  Denial.reflect scope ⟨family b P,opening k b P z initial,advance step⟩

end TimeTravelZF.Inaccessible.Induction.Annotated
