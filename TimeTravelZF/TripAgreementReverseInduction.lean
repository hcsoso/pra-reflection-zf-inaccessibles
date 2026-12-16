import TimeTravelZF.TripAgreementReverseCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Reverse
def establish (ih : Proof Δ (below u v (addr f r g t))) :
    Proof Δ (claim f r g t u v) :=
  .impIntro (ready (PRA.under _ ih) (.logical (.premise .zero))).run

def next (ih : Proof Δ (below u v i)) :
    Proof Δ (below u v (.unary .succ i)) := by
  have idx := Pass.restore (Δ := Δ) i
  have one := establish (f := fst (fst i)) (r := snd (fst i))
    (g := fst (snd i)) (t := snd (snd i))
    ((mapTwo (Inputs.check test) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq _ _ _ _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (u v : Term n)
    (i : Term n) : Proof Δ (below u v i) := by
  let e := pair u v
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have eq : rise e = pair (rise u) (rise v) := by
        simp only [e,pair,rise,Term.rename_binary]
      rw [eq]
      exact .impIntro (next (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def reverse (ok : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare g f s y x) := by
  have L := start (Δ := Δ) s f x y
  have R := start (Δ := Δ) s g y x
  have h := assemble (Rename.initial f (pair s (pair x y))) (Rename.initial g (pair s (pair y x)))
    (L.level.eqTrans R.level.symmEq) (L.state.eqTrans R.state.symmEq)
    (L.left.eqTrans R.right.symmEq) (L.right.eqTrans R.left.symmEq) ok
  exact earlier (all _ _ (.unary .succ (addr f f g g))) (withinSelf _) h

def flipValid (ok : Proof Δ (Joint.valid f g s x y)) : Proof Δ (Joint.valid g f s y x) :=
  .conjIntro (reverse (.conjLeft ok)) (reverse (.conjRight ok))
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
