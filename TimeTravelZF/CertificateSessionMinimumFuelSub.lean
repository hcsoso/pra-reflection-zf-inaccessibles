import TimeTravelZF.CertificateSessionMinimumStandard
import TimeTravelZF.CertificateParameterStatic
import TimeTravelZF.CheckCompile

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.MinimumSize
open Program PRLogic PRA Scan
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs
open Pattern (eval consEval numeralEval)
variable {n m : Nat} {S : Slot 2} {ρ : Fin 2 → Nat}

theorem symbolEval {f : Program n} (lt : peak f < S.arity) :
    eval ρ (S.code f) = program f :=
  (Pattern.Standard.closed (S.unaffected f lt) ρ).symm.trans (numeralEval _ _)

theorem comp {f g : Program n} {xs ys : Arguments m n}
    (unmarked : ¬ S.marked m n) (head : eval ρ (S.code f) = program g)
    (argsEq : eval ρ (S.many xs) = args ys) :
    eval ρ (S.code (.comp f xs)) = program (.comp g ys) := by
  rw [code,ite_eq_right unmarked]
  simp only [Fuel.compose,consEval,numeralEval,head,argsEq,program]

theorem consArgs {f g : Program m} {xs ys : Arguments m n}
    (head : eval ρ (S.code f) = program g) (tail : eval ρ (S.many xs) = args ys) :
    eval ρ (S.many (.cons f xs)) = args (.cons g ys) := by
  rw [many,consEval,head,tail,args]

theorem testArgs {xs ys : Fin n → Program 2}
    (h : ∀ i, eval ρ (S.code (xs i)) = program (ys i)) :
    eval ρ (S.many (Test.pack xs)) = args (Test.pack ys) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Test.pack, Test.pack]
    exact consArgs (h 0) (ih (fun i => h i.succ))

theorem argPeak (xs : Fin n → Program m) (i : Fin n) :
    peak (xs i) ≤ peaks (Test.pack xs) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Test.pack,peaks]
    exact Fin.cases (Nat.le_max_left ..) (fun j => Nat.le_trans (ih (fun i => xs i.succ) j) (Nat.le_max_right ..)) i

theorem testSub {σ τ : Fin m → Term 2}
    (h : ∀ i, eval ρ (S.code (Test.term (σ i))) = program (Test.term (τ i)))
    (t : Term m) (lt : peak (Test.term t) < S.arity) :
    eval ρ (S.code (Test.term (t.subst σ))) = program (Test.term (t.subst τ)) := by
  induction t with
  | var i => exact h i
  | app f xs ih =>
    rw [Test.term,peak] at lt
    simp only [Term.subst, Test.term]
    apply comp (fun e => by cases e.1) (symbolEval (f := f) (S := S) (ρ := ρ) (by omega))
    apply testArgs
    intro i
    exact ih i (Nat.lt_of_le_of_lt (argPeak (fun j => Test.term (xs j)) i) (by omega))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.MinimumSize
