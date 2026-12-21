import TimeTravelZF.CertificateExchangeRoute

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Exchange
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
open Recover (Kind ref small pos shiftLow shiftHigh)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open Walk (Action)
set_option maxHeartbeats 1500000

variable {t : Term n}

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

def substSame (t d : Term n) : Proof Δ (.eq (replaceRef t d d) (.binary Substitution.raise d t)) := by
  let xs := Walk.triple Substitution.step (ref d) d t
  have s := Walk.source (Δ := Δ) (Walk.parameter t) (ref d) d
  have p := Walk.lift (MP.right s)
  have q := Walk.lift (Walk.depth (Δ := Δ) (Walk.parameter t) (ref d) d)
  have e := (mapTwo .sub (Proof.refl (Δ := Δ) d) (addZero d).symmEq).eqTrans (subBound _ _)
  refine (Walk.substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs
    (Walk.lift (MP.left s)) (takeZero _ _ _ xs ((binaryComp .sub _ _ xs q p).eqTrans e) ?_))
  exact takeZero _ _ _ xs ((binaryComp .sub _ _ xs p q).eqTrans e)
    (binaryComp Substitution.raise _ (.proj 2) xs q (.equation (.proj 2 xs)))


end TimeTravelZF.Arithmetic.Certificate.Exchange
