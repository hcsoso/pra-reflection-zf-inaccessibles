import TimeTravelZF.CertificatePathActionInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion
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


open Recover (ref)
open Walk (Action)
open TreeScan (incBound withinFromSub extendBound)
open Lifting (appShape appParts appBound termCases classify listEq listTail moveCount ensure flagLive)
variable {t j : Term n} {bck : Bool}

variable {p : Params n}

open TreeScan.Travel (fst snd pair)

def pack (w d j t : Term n) := pair (pair w d) (pair j t)

structure Decode (Δ : List (Formula n)) (p : Params n) (w d j t : Term n) where
  width : Proof Δ (.eq p.w w)
  depth : Proof Δ (.eq p.d d)
  cut : Proof Δ (.eq p.j j)
  value : Proof Δ (.eq p.t t)

def unpacked (w d j t : Term n) : Decode Δ (unpack (pack w d j t)) w d j t where
  width := (mapOne .leftCode (pairFields.left _ _)).eqTrans (pairFields.left _ _)
  depth := (mapOne .rightCode (pairFields.left _ _)).eqTrans (pairFields.right _ _)
  cut := (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  value := (mapOne .rightCode (pairFields.right _ _)).eqTrans (pairFields.right _ _)

def equation (bck : Bool) (r : Decode Δ (unpack m) w d j t)
    (le : Proof Δ (lower d j)) (h : Proof Δ (expression w x)) :
    Proof Δ (eqT bck (unpack m) x) := by
  have l := TreeScan.replaceBound r.depth.symmEq r.cut.symmEq le
  have ok := (mapTwo Expression.valid (.refl x) r.width).eqTrans h
  exact ((run (Δ := Δ) bck x m).impElim l).conjLeft.impElim ok

def shift (le : Proof Δ (lower d j)) (h : Proof Δ (expression w x)) :
    Proof Δ (.eq (Action.term .shift j (raised d x)) (raised (.unary .succ d) x)) := by
  let r := unpacked (Δ := Δ) w d j .zero
  have e := equation false r le h
  have u := mapTwo Substitution.raise r.depth (.refl x)
  have l := mapOne .leftCode (mapTwo (scan Shift.step) u r.cut)
  exact l.symmEq.eqTrans (e.eqTrans (mapTwo Substitution.raise (mapOne .succ r.depth) (.refl _)))

def cancel (t : Term n) (le : Proof Δ (lower d j)) (h : Proof Δ (expression w x)) :
    Proof Δ (.eq (Action.term (.inst t) j (raised (.unary .succ d) x)) (raised d x)) := by
  let r := unpacked (Δ := Δ) w d j t
  have e := equation true r le h
  have u := mapTwo Substitution.raise (mapOne .succ r.depth) (.refl x)
  have l := mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step) u r.cut r.value)
  exact l.symmEq.eqTrans (e.eqTrans (mapTwo Substitution.raise r.depth (.refl _)))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion