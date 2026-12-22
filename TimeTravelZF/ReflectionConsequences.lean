import TimeTravelZF.UniformReflection
import TimeTravelZF.ReflectionArity
import TimeTravelZF.ReflectionOutput

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open Program Stopping PRLogic Inaccessible Inaccessible.Induction

/-- Fixing the parameter count gives a one-input compiler even if
    some of the parameter positions do not occur in the input. -/
theorem reflectionAtCount (k m : Nat) :
    ∃ F : Program 1, Nonempty (PRA.Proof [] (Uniform.fixedLaw m (Checked.checker k)
      (Uniform.atCount m (Target.statement k)) F)) := by
  obtain ⟨F, ⟨pf⟩, _⟩ := uniformReflection k
  exact ⟨Uniform.atCount m F, ⟨Uniform.narrowAt m _ _ _ pf⟩⟩

/-- Interpreting the outer PRA deduction gives a statement about actual
    outputs, with a typed proof of the reflection sentence at every input. -/
theorem reflectionOutput (k : Nat) :
    ∃ F : Program 2, ∀ (m : Nat) (A : Signed.Formula), A.arity ≤ m →
      ∃ d : HistoryInduction.Proof (language k) [] (Theory.reflection k m A),
        F.eval (two m A.code) = deduction d :=
  outputOfResults (uniformReflection k)

end TimeTravelZF.Arithmetic.Certificate
