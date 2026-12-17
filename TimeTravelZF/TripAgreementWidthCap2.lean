import TimeTravelZF.TripAgreementWidthCap1

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan
namespace Capped
open ObjectWalk Occurrence Inputs


variable {E : Formula n}

def establish (H : Rule u w E) (e : Proof Δ E) (ih : Proof Δ (below u w (pair f r))) :
    Proof Δ (claim f r u w) := by
  let P := Formula.conj (Internal.lower r f) (Internal.lower (fst u) r)
  let A := ObjectWalk.check f r f r u
  have frame : Frame (A :: P :: Δ) f r u w :=
    ⟨E,H,PRA.under A (PRA.under P e),PRA.under A (PRA.under P ih),
      .conjRight (.logical (.premise (.succ .zero))),
      .conjLeft (.logical (.premise (.succ .zero))),.logical (.premise .zero)⟩
  exact .impIntro (.impIntro frame.run)

def next (H : Rule u w E) (e : Proof Δ E) (ih : Proof Δ (below u w i)) :
    Proof Δ (below u w (.unary .succ i)) := by
  have idx := PairRange.allPairs (Δ := Δ) i
  have one := establish (f := fst i) (r := snd i) H e
    ((mapTwo (Inputs.check test) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq _ _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def underHyp (E : Formula n) (H : Rule (rise u) (rise w) E.weaken)
    (i : Term n) : Proof (E :: Δ) (below u w i) := by
  let e := pair u w
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof (E :: Δ) (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have eq : rise e = pair (rise u) (rise w) := by
        simp only [e,pair,rise,Term.rename_binary]
      rw [eq]
      exact .impIntro (next (i := .var 0) H (.logical (.premise (.succ .zero))) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

end Capped
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
