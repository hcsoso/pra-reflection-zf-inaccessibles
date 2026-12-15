import TimeTravelZF.Reflection
import TimeTravelZF.Weakening

/-!
# Using a numerical counterexample in PRA

Write the universal conclusion as ¬∃m ¬δ. The arithmetic proof obligation is to
turn a ZF proof of this sentence and a false instance at m into an explicit ZF
contradiction. Once this is available, the deduction below uses only consistency.
The bounded evaluation algorithm required to supply this obligation is separate.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.PiOne
open PRLogic Stopping PRA

def universal (δ : Signed.Formula) : Signed.Formula := .neg (.ex (.neg δ))

/-- In the innermost context the indices are m, p, n. -/
def counterexample (δ : Signed.Formula) : Formula 3 :=
  (NumberTerms.formula (NumberTerms.under [.var 1]) δ).neg

def bad (f : Program 3) : Term 3 := .ternary f (.var 2) (.var 1) (.var 0)

/-- In particular the certificate does not take consistency as an extra premise. -/
def Certificate (d : Data) (s : Reflection.Symbols) (δ : Signed.Formula) (f : Program 3) :=
  Proof [counterexample δ, (Reflection.checked s (universal δ)).weaken] (d.passes (bad f))

private def reject (d : Data) (t : Term 3) {Δ : List (Formula 3)}
    (pos : Position Δ d.consistency.weaken.weaken.weaken) : Proof Δ (d.passes t).neg := by
  have all : Proof Δ (.all (d.passes (.var 0)).neg) := by
    have h : Proof Δ d.consistency.weaken.weaken.weaken := .logical (.premise pos)
    simpa only [Data.consistency, Data.passes, Formula.neg, Formula.weaken, Formula.rename,
      Term.rename_unary, Term.rename_one, Term.rename, Fin.cases_zero] using h
  simpa only [Data.passes, Formula.instantiate, Formula.neg, Formula.subst,
    Term.subst_unary, Term.subst_one, Term.subst, Fin.cases_zero] using Proof.allElim t all

/-- Close both the numeral and proof variables. This is an object-level PRA deduction. -/
def fromConsistency {d : Data} {s : Reflection.Symbols} {δ : Signed.Formula} {f : Program 3}
    (cert : Certificate d s δ f) :
    Proof [] (.imp d.consistency (Reflection.instanceFor s (universal δ))) := by
  refine .impIntro (.allIntro (.allIntro (.impIntro ?_)))
  let proofCheck := Reflection.checked s (universal δ)
  let Γ := [proofCheck, d.consistency.weaken.weaken]
  show Proof Γ (.imp (.ex (counterexample δ)) .falsum)
  refine .impIntro (.exElim (.logical (.premise .zero)) ?_)
  let Δ := counterexample δ :: (Formula.ex (counterexample δ) :: Γ).map Formula.weaken
  have conflict : Proof Δ (d.passes (bad f)) :=
    embed cert (.keep _ (.skip _ (.keep _ (.skip _ .empty))))
  exact .impElim (reject d (bad f) (.succ (.succ (.succ .zero)))) conflict

def withStop {d : Data} {s : Reflection.Symbols} {δ : Signed.Formula} {f : Program 3}
    (progress : d.Progress) (cert : Certificate d s δ f) :
    WithStop d.game (Reflection.instanceFor s (universal δ)) :=
  .mp (.pra (fromConsistency cert)) (d.consistencyFromProgress progress)

end TimeTravelZF.Arithmetic.PiOne
