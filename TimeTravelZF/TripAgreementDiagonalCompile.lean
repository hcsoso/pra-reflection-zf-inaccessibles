import TimeTravelZF.TripAgreementScopedPresentation
import TimeTravelZF.TripAgreementDiagonalWidth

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

def sizeOnes (d : Term n) : Proof Δ (.eq (size (ones d)) d) := by
  let a : Term (n+1) := size (ones (.var 0))
  let b : Term (n+1) := .var 0
  have h : Proof Δ ((Formula.eq a b).instantiate d) := by
    refine eqInd a b d ?_ ?_
    · simp only [a,b,ones,size,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (walkZero mark .zero)).eqTrans sizeNil
    · simp only [a,b,ones,size,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact (mapOne Lists.size (onesNext (.var 0))).eqTrans
        ((sizeCons _ _).eqTrans (mapOne .succ assumeEq))
  simpa only [a,b,ones,size,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero] using h

def getMark (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (.eq (Env.get (ones d) i) .one) := by
  have eq := (canonical (Δ := Δ) (ones d)).eqTrans (mapTwo (walk mark) (sizeOnes d) (.refl .zero))
  have h := Joint.marked (replaceBound (sizeOnes d).symmEq (.refl _) lt)
  exact (mapTwo getDefault eq.symmEq (.refl i)).eqTrans h

def marks (d : Term n) (E : Formula n) : Scoped.Reads Joint.probe d (ones d) (ones d) E where
  get := by
    intro Γ i _ lt
    exact Occurrence.transport (getMark lt).symmEq (getMark lt).symmEq Joint.probeOne

/-- Source scope suffices at compile time, before any actual board exists. -/
def compile (P : Scoped.Presentation Δ d f) : Proof Δ (accepts d f) := by
  refine write (Relabel.recodeBoth P.eq (Scoped.root P.scope (Proof.refl d) ?_))
  have eq : rise (ones d) = ones (rise d) := by simp only [ones,rise,Term.rename_binary,Term.rename_zero]
  rw [Joint.riseProbe,eq]
  exact marks _ _

def deny (ok : Proof Δ (accepts d f)) : Proof Δ (accepts d (tagTerm 8 f)) :=
  write (Pass.negate (read ok))

def join (l : Proof Δ (accepts d f)) (r : Proof Δ (accepts d g)) :
    Proof Δ (accepts d (joinCode 9 f g)) :=
  write (Pass.combine (read l) (read r))

def openBinder (ok : Proof Δ (accepts d (tagTerm 10 f))) :
    Proof Δ (accepts (.unary .succ d) f) :=
  write (Pass.bindings (onesNext d) (onesNext d) (Pass.underObject (read ok) Joint.probeOne))

def rejectEmpty (i j : Term n) : Proof Δ (accepts .zero (joinCode 1 i j)).neg := by
  let P := accepts .zero (joinCode 1 i j)
  have h := read (Δ := P :: Δ) (d := .zero) (f := joinCode 1 i j) (.logical (.premise .zero))
  have e := pairElim (s := Joint.probe) (x := ones .zero) (y := ones .zero)
    (a := i) (b := j) (c := i) (d := j) 1 (by decide) h
  have one := Proof.conjLeft (Joint.forced (.conjLeft e))
  have eq := (mappedNil (Δ := P :: Δ) (.proj 1) .one).eqTrans (walkZero mark .zero).symmEq
  have bad := Joint.present ((mapTwo getDefault eq (.refl i)).eqTrans one)
  exact .impIntro (.impElim (.succNotZero i) (endFit (replaceBound sizeNil (.refl _) bad)))
end DiagonalRead
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
