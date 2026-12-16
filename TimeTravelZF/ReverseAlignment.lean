import TimeTravelZF.ReverseStep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script
open ZF.ScriptStack
variable (g f : Program 2)

def alignedBack (p s i : Term n) : Proof Δ (backLaw g f p s i) := by
  let A := backLaw g f (rise p) (rise s) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,backLaw,aligned,lower,values,rewind,beginPass,savedLog,logged,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact backZero g f _ _
    · simp only [A,backLaw,aligned,lower,values,rewind,beginPass,savedLog,logged,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact backNext g f _ _ _
  simpa only [A,backLaw,aligned,lower,values,rewind,beginPass,savedLog,logged,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def gapBound {p j : Term n} (h : Proof Δ (lower p j)) :
    Proof Δ (lower p (.binary .sub p j)) := withinOf ((addComm _ j).eqTrans h)

def gapTwice {p j : Term n} (h : Proof Δ (lower p j)) :
    Proof Δ (.eq (.binary .sub p (.binary .sub p j)) j) :=
  (mapTwo .sub h.symmEq (.refl _)).eqTrans (cancelAdd _ _)

def alignedAt (p s j : Term n) (h : Proof Δ (lower p j)) :
    Proof Δ (aligned g (savedLog f p s) (savedLog f j s)) :=
  alignedCongr g (mapOne .rightCode (mapTwo (logRun (scriptStep f)) (gapTwice h) (.refl s)))
    (.impElim (alignedBack g f p s _) (gapBound h))

def builtAt (p s j : Term n) := values g (savedLog f p s) (savedLog f j s)

def builtStart (p s : Term n) : Proof Δ (.eq (builtAt g f p s p) .zero) :=
  valuesStart g _

def builtIdle (p s j : Term n) (empty : Proof Δ (.eq (cellAt (stackAt f j s)) .zero)) :
    Proof Δ (.eq (builtAt g f p s j) (builtAt g f p s (.unary .succ j))) :=
  valuesCongr g _ (Proof.conjRight (noVisit f j s empty)).symmEq

def builtVisit (p s j : Term n) (bound : Proof Δ (lower p (.unary .succ j)))
    (live : Proof Δ (Formula.eq (cellAt (stackAt f j s)) .zero).neg) :
    Proof Δ (.eq (builtAt g f p s j)
      (.binary g (front (stackAt f j s)) (builtAt g f p s (.unary .succ j)))) := by
  have e := Proof.conjRight (visit f j s live)
  have h := alignedCongr g e (alignedAt g f p s _ bound)
  exact (mapOne .rightCode (rewindPop g h)).eqTrans ((pairFields.right _ _).eqTrans
    (mapTwo g (.refl _) (valuesCongr g _ e.symmEq)))

def builtEnd (p s : Term n) :
    Proof Δ (.eq (builtAt g f p s .zero) (.unary (assembleP g) (savedLog f p s))) :=
  (valuesCongr g _ (savedZero f s)).eqTrans (valuesEnd g _)

def compiledTop (p : Term n) :
    Proof Δ (.eq (.unary (compiler g) p) (.unary .leftCode
      (.unary .pred (builtAt g rules p (firstState p .zero) .zero)))) :=
  (compilerEquation g p).eqTrans (mapOne .leftCode (mapOne .pred (builtEnd g rules p _).symmEq))

def compiledNode (p x tail : Term n)
    (h : Proof Δ (.eq (builtAt g rules p (firstState p .zero) .zero) (.binary .nodeCode x tail))) :
    Proof Δ (.eq (.unary (compiler g) p) x) :=
  (compiledTop g p).eqTrans ((mapOne .leftCode
    ((mapOne .pred (h.eqTrans (nodeEq _ _))).eqTrans (predSucc _))).eqTrans (pairFields.left _ _))

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
