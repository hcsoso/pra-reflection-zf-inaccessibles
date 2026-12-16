import TimeTravelZF.TripAgreementProofTreeRebuild

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

/-- A reversed path uses one node per direction. Both the direction
and the preceding path fit below the previous bound. -/
def grow : Program 3 :=
  let x : Program 3 := succ.apply₁ (.proj 1)
  mul.apply₂ x x
def limitCode : Program 2 := .recNat (.proj 0) grow
def limit (d : Term n) := Term.binary limitCode d .one

def next (d : Term n) :
    Proof Δ (.eq (limit (.unary .succ d)) (sq (.unary .succ (limit d)))) := by
  let ys := input d (limit d) .one
  have e := unaryComp (Δ := Δ) .succ (.proj 1) ys (.equation (.proj 1 ys))
  exact (recStep d .one (.proj 0) grow).eqTrans (binaryComp .mul _ _ ys e e)

def capacity (lo : Proof Δ (Internal.lower (limit d) a))
    (hi : Proof Δ (Internal.lower (limit d) b)) :
    Proof Δ (Internal.lower (limit (.unary .succ d)) (push a b)) := by
  exact replaceBound (next d).symmEq (nodeEq _ _).symmEq (by
    refine casesOf (P := Internal.lower a b) (Q := upper a b) (Internal.compare a b) ?_ ?_
    · exact extendBound (Compare.squareBound (incBound (PRA.under _ lo))) (Compare.ceilingLeft assumeEq)
    · exact extendBound (Compare.squareBound (incBound (PRA.under _ hi)))
        (keyCeiling (fitOfGap (show Proof (upper a b :: Δ) (upper a b) from assumeEq))))

def grows (d : Term n) : Proof Δ (Internal.lower (limit (.unary .succ d)) (limit d)) :=
  withinPrev (extendBound (capacity (withinSelf (limit d)) (withinSelf _)) (bodySmaller _ _))

def upwards (d a : Term n) :
    Proof Δ (Internal.lower (limit (plus d a)) (limit d)) := by
  let A := Internal.lower (limit (plus (rise d) (.var 0))) (limit (rise d))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Internal.lower,limit,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact replaceBound (mapTwo limitCode (addZero d).symmEq (.refl .one)) (.refl _) (withinSelf _)
    · simp only [A,Internal.lower,limit,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (extendBound (replaceBound
        (mapTwo limitCode (addSucc (rise d) (.var 0)).symmEq (.refl .one)) (.refl _)
        (grows (plus (rise d) (.var 0)))) assumeEq)
  simpa only [A,Internal.lower,limit,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim a h

def monotone (le : Proof Δ (Internal.lower d i)) :
    Proof Δ (Internal.lower (limit d) (limit i)) :=
  replaceBound (mapTwo limitCode le (.refl _)) (.refl _) (upwards i (.binary .sub d i))

def unit (d : Term n) : Proof Δ (Internal.lower (limit d) .one) :=
  by
    let args : Fin 1 → Term n := Fin.cases .one Fin.elim0
    have pr : Proof Δ (.eq (.app (.proj 0) args) (args 0)) := .equation (.proj 0 args)
    have first : Proof Δ (.eq (limit .zero) .one) := (recBase .one (.proj 0) grow).eqTrans pr
    exact replaceBound (.refl _) first (monotone (fitOfGap (zeroAdd d)))
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
