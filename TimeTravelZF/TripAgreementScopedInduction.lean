import TimeTravelZF.TripAgreementScopedCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
def Frame.run (H : Frame Δ f r k E) : Proof Δ (resultAt f r k) := by
  refine byFormula H.scope ?_
  intro j lt
  refine .impIntro ?_
  have eq : Proof (Formula.eq f (tagTerm j (tl f)) :: Δ) (.eq f (tagTerm j (tl f))) := assumeEq
  have H' := (H.weaken _).change eq
  refine recode (mapOne TriggerKeys.embedCode eq) ?_
  match j with
  | 0 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 0 (tl f)) :: Δ) 0 (tl f)
    exact recode (mapOne TriggerKeys.embedCode e) (atom 0 (by decide) (H'.change e))
  | 1 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 1 (tl f)) :: Δ) 1 (tl f)
    exact recode (mapOne TriggerKeys.embedCode e) (atom 1 (by decide) (H'.change e))
  | 2 => exact negative H'
  | 3 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 3 (tl f)) :: Δ) 3 (tl f)
    exact recode (mapOne TriggerKeys.embedCode e) (joined (H'.change e))
  | 4 => exact quantified H'
  | j+5 => exact False.elim (by omega)

def establish (rule : Rule k E) (ev : Proof Δ E) (ih : Proof Δ (below k (pair f r))) :
    Proof Δ (claim f r k) := by
  let P := premises f r k
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have A := Proof.conjRight h
  exact .impIntro (Frame.run ⟨rule,PRA.under P ev,PRA.under P ih,.conjLeft h,
    ⟨.conjLeft A,.conjLeft (.conjRight A)⟩,.conjRight (.conjRight A)⟩)

def next (rule : Rule k E) (ev : Proof Δ E) (ih : Proof Δ (below k i)) :
    Proof Δ (below k (.unary .succ i)) := by
  have one := establish (f := fst i) (r := snd i) rule ev
    ((mapTwo (Inputs.check test) (PairRange.allPairs i) (.refl _)).eqTrans ih)
  rw [← inst] at one
  have h := (testEq _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test (PairRange.allPairs i).symmEq (.refl _)).eqTrans h)).eqTrans ih

def all (ev : Proof Δ E) (rule : Rule (rise k) E.weaken) (i : Term n) : Proof Δ (below k i) := by
  let A := Inputs.passes test (.var 0) (rise k)
  have h : Proof (E :: Δ) (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test k
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (next (i := .var 0) rule (.logical (.premise (.succ .zero))) assumeEq)
  have p := Proof.impElim (.impIntro h) ev
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i p
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
