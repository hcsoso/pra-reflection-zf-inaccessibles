import TimeTravelZF.ContextImage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def failure (f : Program 1) (g a i : Term n) :=
  Formula.conj (missing f (after g i) a) (Internal.lower (.binary .sub g i) (after g i))

def failureStart (f : Program 1) (g a : Term n) (h : Proof Δ (missing f g a)) :
    Proof Δ (failure f g a .zero) := by
  have eq := walkZero (Δ := Δ) headP g
  refine .conjIntro (.conjIntro (memTransport eq (.refl _) (.conjLeft h)) (.impIntro ?_))
    (startFit g)
  exact .impElim (PRA.under _ (Proof.conjRight h))
    (memTransport (mapOne (imageP f) (PRA.under _ eq.symmEq)) (.refl _) assumeEq)

def failureNext (f : Program 1) (g a i : Term n) (h : Proof Δ (failure f g a i)) :
    Proof Δ (failure f g a (.unary .succ i)) := by
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases (after g i) Fin.elim0) (.refl _))
  have bad := Proof.conjLeft h
  exact .conjIntro (moveMissing f bad step)
    (nextFit g i (memLive (Proof.conjLeft bad)) (.conjRight h))

/-- A lost member would still be lost after walking the entire input.
The induction formula uses only quantifier-free arithmetic. -/
def failureEnd (f : Program 1) (g a : Term n) (bad : Proof Δ (missing f g a)) :
    Proof Δ (failure f g a g) := by
  let A := failure f (rise g) (rise a) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.conj (.eq _ _) (.imp (.eq _ _) .falsum)) (.eq _ _)) ?_ ?_
    · simp only [A,failure,missing,present,after,imageOf,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact failureStart f g a bad
    · simp only [A,failure,missing,present,after,imageOf,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (failureNext f (rise g) (rise a) (.var 0) (.logical (.premise .zero)))
  simpa only [A,failure,missing,present,after,imageOf,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_one,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h

def mapMember (f : Program 1) {g a : Term n} (mem : Proof Δ (present g a)) :
    Proof Δ (present (imageOf f g) (.unary f a)) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have bad := failureEnd f g a (.conjIntro (PRA.under _ mem) (.logical (.premise .zero)))
  exact .absurd (.impElim (memLive (Proof.conjLeft (Proof.conjLeft bad)))
    (finalZero g (Proof.conjRight bad)))

def translateMember {g a : Term n} (mem : Proof Δ (present g a)) :
    Proof Δ (present (translated g) (rendered a)) :=
  mapMember (Source.render ZF.Bisimulation.templates) mem

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
