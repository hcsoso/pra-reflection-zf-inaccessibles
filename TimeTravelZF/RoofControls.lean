import TimeTravelZF.RoofAbove

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def controlsMap (e : Proof Δ (.eq s t)) : Proof Δ (.eq (controls s) (controls t)) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .rightCode e))

def controlsBirth (N s t : Term n) : Proof Δ (.eq (controls (born N s t)) (controls s)) := by
  have rest := (mapOne .rightCode (board (Δ := Δ) N s t)).eqTrans (pairFields.right _ _)
  exact (mapOne .rightCode rest).eqTrans (pairFields.right _ _)

def Growth.controlsEq {p : Program 3} {st : Term n} (G : Growth p) (k : Term n)
    (start : Proof Δ (.eq (.ternary p .zero st N) s)) :
    Proof Δ (.eq (controls (.ternary p k st N)) (controls s)) := by
  let a := controls (.ternary p (.var 0) (rise st) (rise N))
  let b := rise (controls s)
  have e : Proof Δ ((Formula.eq a b).instantiate k) := by
    refine eqInd a b k ?_ ?_
    · simp only [a,b,controls,snd,Formula.instantiate,Formula.subst,
        Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact controlsMap start
    · simp only [a,b,controls,snd,atSuccessor,Formula.subst,
        Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact (controlsMap (G.step (rise N) (rise st) (.var 0)).2).eqTrans
        ((controlsBirth _ _ _).eqTrans assumeEq)
  simpa only [a,b,controls,snd,Formula.instantiate,Formula.subst,
    Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using e

def controlCode : Program 3 :=
  ifOne Code.budget (pairCode.apply₂ (.proj 0) (succ.apply₁ Code.base))
    (pairCode.apply₂ (pred.apply₁ Code.budget) Code.pin)

def outputControls (N s x k : Term n) :
    Proof Δ (.eq (controls (output N s x k)) (.app controlCode (args N s x k))) := by
  have m := growIns.controlsEq (Δ := Δ) k (beginIns N s x k)
  have l := growLoop.controlsEq (Δ := Δ) k (loopZero N (mid N s x k))
  have board := (mapOne .rightCode (prepareEq (Δ := Δ) N s x k)).eqTrans (pairFields.right _ _)
  have rest := (mapOne .rightCode board).eqTrans (pairFields.right _ _)
  exact l.eqTrans (m.eqTrans ((mapOne .rightCode rest).eqTrans (pairFields.right _ _)))

def reset (N x k : Term n) (one : Proof Δ (.eq (amount s) .one)) :
    Proof Δ (.eq (controls (output N s x k)) (pair N (.unary .succ x))) := by
  let ys := args N s x k
  have f := projections (Δ := Δ) N s x k
  exact (outputControls _ _ _ _).eqTrans (Orient.selectYes (f.budget.eqTrans one)
    (binaryComp .pairCode (.proj 0) _ ys (.equation (.proj 0 ys)) (unaryComp .succ _ ys f.start)))

def decrement (N x k : Term n) (ne : Proof Δ (Formula.eq (amount s) .one).neg) :
    Proof Δ (.eq (controls (output N s x k)) (pair (.unary .pred (amount s)) (pin s))) := by
  let ys := args N s x k
  have f := projections (Δ := Δ) N s x k
  exact (outputControls _ _ _ _).eqTrans (Orient.selectNo (p := Code.budget)
    (.impIntro (.impElim (PRA.under _ ne) ((PRA.under _ f.budget.symmEq).eqTrans assumeEq)))
    (binaryComp .pairCode _ _ ys (unaryComp .pred _ ys f.budget) f.pointer))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
