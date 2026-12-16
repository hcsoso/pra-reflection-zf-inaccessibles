import TimeTravelZF.TripAgreementTripleCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Triple
variable {E : Formula n}

def establish (H : Rule u v a b w E) (e : Proof Δ E)
    (ih : Proof Δ (below u v a b w (key f r g t h p))) :
    Proof Δ (claim f r g t h p u v a b w) :=
  .impIntro (ready H (PRA.under _ e) (PRA.under _ ih) (.logical (.premise .zero))).run

def next (H : Rule u v a b w E) (e : Proof Δ E) (ih : Proof Δ (below u v a b w i)) :
    Proof Δ (below u v a b w (.unary .succ i)) := by
  have idx := (mapTwo .pairCode (Pass.restore (Δ := Δ) (fst i))
    (PairRange.allPairs (snd i))).eqTrans (PairRange.allPairs i)
  have one := establish (f := fst (fst (fst i))) (r := snd (fst (fst i)))
    (g := fst (snd (fst i))) (t := snd (snd (fst i))) (h := fst (snd i)) (p := snd (snd i)) H e
    ((mapTwo (Inputs.check test) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def underHyp (E : Formula n) (H : Rule (rise u) (rise v) (rise a) (rise b) (rise w) E.weaken)
    (i : Term n) : Proof (E :: Δ) (below u v a b w i) := by
  let e := params u v a b w
  let A := Inputs.passes test (.var 0) (rise e)
  have all : Proof (E :: Δ) (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have eq : rise e = params (rise u) (rise v) (rise a) (rise b) (rise w) := by
        simp only [e,params,pair,rise,Term.rename_binary]
      rw [eq]
      exact .impIntro (next (i := .var 0) H (.logical (.premise (.succ .zero))) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def applyWith (e : Proof Δ E) (H : Rule (rise u) (rise v) (rise a) (rise b) (rise w) E.weaken)
    (args : Proof Δ (premise f f g g h h u v a b)) :
    Proof Δ (ObjectWalk.check f f h h w) :=
  earlier (.impElim (.impIntro (underHyp E H (.unary .succ (key f f g g h h)))) e)
    (withinSelf _) args
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
