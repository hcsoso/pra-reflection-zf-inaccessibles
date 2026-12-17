import TimeTravelZF.TripAgreementDiagonalFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace DiagonalRead

variable {E : Formula n}

def establish (H : Rule u w E) (e : Proof Δ E) (ih : Proof Δ (below u w (pair f r))) :
    Proof Δ (claim f r u w) := by
  let P := Internal.lower r f
  let A := ObjectWalk.check f r f r u
  have frame : Frame (A :: P :: Δ) f r u w :=
    ⟨E,H,PRA.under A (PRA.under P e),PRA.under A (PRA.under P ih),
      .logical (.premise (.succ .zero)),.logical (.premise .zero)⟩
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

def applyWith (e : Proof Δ E) (H : Rule (rise u) (rise w) E.weaken)
    (A : Proof Δ (ObjectWalk.check f f f f u)) : Proof Δ (ObjectWalk.check f f f f w) :=
  earlier (.impElim (.impIntro (underHyp E H (.unary .succ (pair f f)))) e)
    (withinSelf _) (withinSelf _) A

def fromProbe (guard : Proof Δ (matchesAt Joint.probe d (Joint.mask x) (Joint.mask y) i i))
    (rows : Proof Δ (Rows.done s g x y)) : Proof Δ (matchesAt s d x y i i) := by
  refine .conjIntro (.conjLeft guard) (.impIntro ?_)
  let P := Internal.lower i d
  have edge := Proof.impElim (.conjRight (PRA.under P guard)) assumeEq
  have lt := Joint.present (Proof.conjLeft (Joint.forced (Proof.conjRight edge)))
  have live := PRA.under P rows
  exact .conjIntro (.conjLeft edge) (Rows.recovered live (replaceBound (.conjLeft live) (.refl _) lt))

def recoverRule (k s g x y : Term n) :
    Rule (world k Joint.probe (Joint.mask x) (Joint.mask y)) (world k s x y)
      (Rows.done s g x y) where
  slot := by
    intro Γ r i rows guard
    exact (Joint.context k s x y r).give
      (fromProbe ((Joint.context k Joint.probe (Joint.mask x) (Joint.mask y) r).take guard) rows)

def recover (rows : Proof Δ (Rows.done s g x y)) (guard : Proof Δ (Joint.inScope f f x y)) :
    Proof Δ (Joint.valid f f s x y) := by
  refine .conjIntro (applyWith (u := world f Joint.probe (Joint.mask x) (Joint.mask y))
    (w := world f s x y) rows ?_ guard) guard
  rw [Joint.riseWorld,Joint.riseWorld,Joint.riseProbe,Joint.riseMask,Joint.riseMask,Scoped.riseDone]
  exact recoverRule _ _ _ _ _
end DiagonalRead
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
