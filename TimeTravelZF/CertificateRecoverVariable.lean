import TimeTravelZF.CertificateRecoverRoute

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Recover
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

def ref (x : Term n) := cons .zero x

def small (h : Proof Δ (lower d x)) : Proof Δ (.eq (.binary .sub x d) .zero) :=
  (mapTwo .sub (.refl _) h.symmEq).eqTrans (subBound _ _)

def pos (h : Proof Δ (lower d (.unary .succ x))) :
    Proof Δ (.eq (.binary .sub d x) (.unary .succ (.unary .pred (.binary .sub d x)))) :=
  (zeroCases _).impElim (TreeScan.diffLive h)

def shiftLow (h : Proof Δ (lower d (.unary .succ x))) :
    Proof Δ (.eq (Walk.Action.term .shift d (ref x)) (ref x)) := by
  let xs := Walk.frame Walk.ordinary (ref x) d
  have s := Walk.source (Δ := Δ) Walk.ordinary (ref x) d
  have e := binaryComp .sub _ _ xs (Walk.depth Walk.ordinary (ref x) d) (MP.right s)
  exact (Walk.shiftOpen _ _).eqTrans (takeZero _ Shift.variableP _ xs (MP.left s)
    (pairAt (.equation (.zero xs)) (takeSucc _ _ _ xs (e.eqTrans (pos h)) (MP.right s))))

def shiftHigh (h : Proof Δ (lower x d)) :
    Proof Δ (.eq (Walk.Action.term .shift d (ref x)) (ref (.unary .succ x))) := by
  let xs := Walk.frame Walk.ordinary (ref x) d
  have s := Walk.source (Δ := Δ) Walk.ordinary (ref x) d
  have e := binaryComp .sub _ _ xs (Walk.depth Walk.ordinary (ref x) d) (MP.right s)
  exact (Walk.shiftOpen _ _).eqTrans (takeZero _ Shift.variableP _ xs (MP.left s)
    (pairAt (.equation (.zero xs)) (takeZero _ _ _ xs (e.eqTrans (small h))
      (unaryComp .succ _ xs (MP.right s)))))

def climb (d : Term n) : Proof Δ (.eq (.binary Substitution.raise d fresh) (ref d)) := by
  let a : Term (n+1) := .binary Substitution.raise (.var 0) fresh
  let b : Term (n+1) := ref (.var 0)
  have h : Proof Δ ((Formula.eq a b).instantiate d) := by
    refine eqInd a b d ?_ ?_
    · simp only [a,b,fresh,ref,cons,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      exact Walk.raisedZero _
    · simp only [atSuccessor,a,b,fresh,ref,cons,Formula.subst,Term.subst_binary,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      let i : Term (n+1) := .var 0
      let y := Term.binary Substitution.raise i fresh
      let xs := Scan.inputs i y fresh
      refine (recStep i fresh (.proj 0) (Shift.expr.apply₂ (.proj 1) (.zero 3))).eqTrans ?_
      refine (binaryComp Shift.expr (.proj 1) (.zero 3) xs
        ((Proof.equation (.proj 1 xs)).eqTrans assumeEq) (.equation (.zero xs))).eqTrans ?_
      exact (Walk.Action.shiftTerm _ _).eqTrans (shiftHigh (TreeScan.withinFromSub (zeroSub i)))
  simpa only [a,b,fresh,ref,cons,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,Term.subst,Fin.cases_zero] using h

def replaceRef (x d : Term n) := Walk.Action.term (.inst fresh) d (ref x)

def substLow (h : Proof Δ (lower d (.unary .succ x))) :
    Proof Δ (.eq (replaceRef x d) (ref x)) := by
  let xs := Walk.triple Substitution.step (ref x) d fresh
  have s := Walk.source (Δ := Δ) (Walk.parameter fresh) (ref x) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter fresh) (ref x) d)
  exact (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeSucc _ _ _ xs ((binaryComp .sub _ _ xs q p).eqTrans (pos h))
      (pairAt (.equation (.zero xs)) p)))

def substHigh (h : Proof Δ (lower x (.unary .succ d))) :
    Proof Δ (.eq (replaceRef x d) (ref (.unary .pred x))) := by
  let xs := Walk.triple Substitution.step (ref x) d fresh
  have s := Walk.source (Δ := Δ) (Walk.parameter fresh) (ref x) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter fresh) (ref x) d)
  refine (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeZero _ _ _ xs
      ((binaryComp .sub _ _ xs q p).eqTrans (small (withinPrev h))) ?_))
  exact takeSucc _ _ _ xs ((binaryComp .sub _ _ xs p q).eqTrans (pos h))
    (pairAt (.equation (.zero xs)) (unaryComp .pred _ xs p))

def substSame (d : Term n) : Proof Δ (.eq (replaceRef d d) (ref d)) := by
  let xs := Walk.triple Substitution.step (ref d) d fresh
  have s := Walk.source (Δ := Δ) (Walk.parameter fresh) (ref d) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter fresh) (ref d) d)
  have e := (mapTwo .sub (Proof.refl (Δ := Δ) d) (addZero d).symmEq).eqTrans (subBound _ _)
  refine (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeZero _ _ _ xs ((binaryComp .sub _ _ xs q p).eqTrans e) ?_))
  exact takeZero _ _ _ xs ((binaryComp .sub _ _ xs p q).eqTrans e)
    ((binaryComp Substitution.raise _ (.proj 2) xs q (.equation (.proj 2 xs))).eqTrans (climb d))

end TimeTravelZF.Arithmetic.Certificate.Recover
