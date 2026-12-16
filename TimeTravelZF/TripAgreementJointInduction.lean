import TimeTravelZF.TripAgreementJointCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Joint
variable {E : Formula n}

def establish (H : Conditional u v w E) (e : Proof Δ E) (ih : Proof Δ (below u v w (addr f r g t))) :
    Proof Δ (claim f r g t u v w) := by
  let P := Internal.lower r f
  let Q := Internal.lower t g
  let A := ObjectWalk.check f r g t u
  let B := ObjectWalk.check f r g t v
  have frame : Frame (B :: A :: Q :: P :: Δ) f r g t u v w :=
    ⟨E,H,PRA.under B (PRA.under A (PRA.under Q (PRA.under P e))),
      PRA.under B (PRA.under A (PRA.under Q (PRA.under P ih))),
      .logical (.premise (.succ (.succ (.succ .zero)))),
      .logical (.premise (.succ (.succ .zero))),
      .logical (.premise (.succ .zero)),.logical (.premise .zero)⟩
  exact .impIntro (.impIntro (.impIntro (.impIntro frame.run)))

def next (H : Conditional u v w E) (e : Proof Δ E) (ih : Proof Δ (below u v w i)) :
    Proof Δ (below u v w (.unary .succ i)) := by
  have idx := Pass.restore (Δ := Δ) i
  have one := establish (f := fst (fst i)) (r := snd (fst i))
    (g := fst (snd i)) (t := snd (snd i)) H e
    ((mapTwo (Inputs.check test) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def underHyp (E : Formula n) (H : Conditional (rise u) (rise v) (rise w) E.weaken)
    (i : Term n) : Proof (E :: Δ) (below u v w i) := by
  let e := pair u (pair v w)
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof (E :: Δ) (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have eq : rise e = pair (rise u) (pair (rise v) (rise w)) := by
        simp only [e,pair,rise,Term.rename_binary]
      rw [eq]
      exact .impIntro (next (i := .var 0) H (.logical (.premise (.succ .zero))) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def all (H : Rule (rise u) (rise v) (rise w)) (i : Term n) : Proof Δ (below u v w i) :=
  .impElim (.impIntro (underHyp (.eq .zero .zero)
    ⟨fun _ A B => H.slot A B⟩ i)) (.refl _)

def applyWith (e : Proof Δ E) (H : Conditional (rise u) (rise v) (rise w) E.weaken)
    (A : Proof Δ (ObjectWalk.check f f g g u)) (B : Proof Δ (ObjectWalk.check f f g g v)) :
    Proof Δ (ObjectWalk.check f f g g w) :=
  earlier (.impElim (.impIntro (underHyp E H (.unary .succ (addr f f g g)))) e)
    (withinSelf _) (withinSelf _) (withinSelf _) A B

def prove (H : Rule (rise u) (rise v) (rise w))
    (A : Proof Δ (ObjectWalk.check f f g g u)) (B : Proof Δ (ObjectWalk.check f f g g v)) :
    Proof Δ (ObjectWalk.check f f g g w) :=
  earlier (all H (.unary .succ (addr f f g g))) (withinSelf _) (withinSelf _) (withinSelf _) A B
end Joint
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
