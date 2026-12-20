import TimeTravelZF.CertificateInstanceList

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Instancing
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (count)

open TreeScan.Travel (fst snd pair)
open Lifting (ensure flagLive)

open Recover (ref small pos)
open TreeScan (extendBound replaceBound positiveOf)
open Lifting (varBound)
variable (t : Term n)

def replaceRef (t x d : Term n) := Walk.Action.term (.inst t) d (ref x)

def substLow (h : Proof Δ (lower d (.unary .succ x))) :
    Proof Δ (.eq (replaceRef t x d) (ref x)) := by
  let xs := Walk.triple Substitution.step (ref x) d t
  have s := Walk.source (Δ := Δ) (Walk.parameter t) (ref x) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter t) (ref x) d)
  exact (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeSucc _ _ _ xs ((binaryComp .sub _ _ xs q p).eqTrans (pos h))
      (pairAt (.equation (.zero xs)) p)))

def substHigh (h : Proof Δ (lower x (.unary .succ d))) :
    Proof Δ (.eq (replaceRef t x d) (ref (.unary .pred x))) := by
  let xs := Walk.triple Substitution.step (ref x) d t
  have s := Walk.source (Δ := Δ) (Walk.parameter t) (ref x) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter t) (ref x) d)
  refine (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeZero _ _ _ xs
      ((binaryComp .sub _ _ xs q p).eqTrans (small (withinPrev h))) ?_))
  exact takeSucc _ _ _ xs ((binaryComp .sub _ _ xs p q).eqTrans (pos h))
    (pairAt (.equation (.zero xs)) (unaryComp .pred _ xs p))

def substSame (d : Term n) : Proof Δ (.eq (replaceRef t d d) (.binary Substitution.raise d t)) := by
  let xs := Walk.triple Substitution.step (ref d) d t
  have s := Walk.source (Δ := Δ) (Walk.parameter t) (ref d) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter t) (ref d) d)
  have e := (mapTwo .sub (Proof.refl (Δ := Δ) d) (addZero d).symmEq).eqTrans (subBound _ _)
  refine (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeZero _ _ _ xs ((binaryComp .sub _ _ xs q p).eqTrans e) ?_))
  exact takeZero _ _ _ xs ((binaryComp .sub _ _ xs p q).eqTrans e)
    (binaryComp Substitution.raise _ (.proj 2) xs q (.equation (.proj 2 xs)))

def shiftOk (h : Proof Δ (expression w x)) :
    Proof Δ (expression (.unary .succ w) (.binary Shift.expr x .zero)) := by
  have p := (Lifting.run (Δ := Δ) Lifting.localStep w .zero x).conjLeft.impElim
    ((mapTwo Expression.valid (.refl x) (addZero w)).eqTrans h)
  exact (mapTwo Expression.valid (.refl _) (mapOne .succ (addZero w).symmEq)).eqTrans p

def raiseStep (w i t : Term n)
    (h : Proof Δ (expression (room w i) (.binary Substitution.raise i t))) :
    Proof Δ (expression (room w (.unary .succ i)) (.binary Substitution.raise (.unary .succ i) t)) := by
  let y := Term.binary Substitution.raise i t
  let xs := Scan.inputs i y t
  have e := (recStep (Δ := Δ) i t (.proj 0) (Shift.expr.apply₂ (.proj 1) (.zero 3))).eqTrans
    (binaryComp Shift.expr (.proj 1) (.zero 3) xs (.equation (.proj 1 xs)) (.equation (.zero xs)))
  exact (mapTwo Expression.valid e (addSucc w i)).eqTrans (shiftOk h)

def raiseOk (d : Term n) (h : Proof Δ (expression w t)) :
    Proof Δ (expression (room w d) (.binary Substitution.raise d t)) := by
  let a : Term (n+1) := .binary Expression.valid (.binary Substitution.raise (.var 0) (rise t))
    (room (rise w) (.var 0))
  have p : Proof Δ ((Formula.eq a .one).instantiate d) := by
    refine eqInd a .one d ?_ ?_
    · simp only [a,room,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Expression.valid (Walk.raisedZero t) (addZero w)).eqTrans h
    · simp only [a,room,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact raiseStep (rise w) (.var 0) (rise t) assumeEq
  simpa only [a,room,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using p

end TimeTravelZF.Arithmetic.Certificate.Instancing
