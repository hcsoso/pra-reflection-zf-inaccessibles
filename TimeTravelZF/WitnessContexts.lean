import TimeTravelZF.WitnessSelection

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Source.Family (arg lawP atom testP lhs rhs)
variable {xs : Fin 2 → Term n} {p q u v : Program 2}

open Source.Family (challengeCode challengeLift forwardCode liftedForward reverseOpenCode liftedReverse)

def Shift (Δ : List (Formula n)) (xs : Fin 2 → Term n) (p q : Program 2) :=
  Proof Δ (.eq (imageOf Commute.targetLift (.app p xs)) (.app q xs))

def empty (xs : Fin 2 → Term n) : Shift Δ xs Source.Family.nil.p Source.Family.nil.p :=
  (mapOne (imageP Commute.targetLift) (numeralEquation xs 0)).eqTrans
    ((imageNil _).eqTrans (numeralEquation xs 0).symmEq)

def cons (h : On Δ xs liftIndex 0 0 p q) (rest : Shift Δ xs u v) :
    Shift Δ xs (Source.Matrix.cons p u) (Source.Matrix.cons q v) :=
  (mapOne (imageP Commute.targetLift) (binaryComp .nodeCode p u xs (.refl _) (.refl _))).eqTrans
    ((imageCons _ _ _).eqTrans ((mapTwo .nodeCode (lifted h) rest).eqTrans
      (binaryComp .nodeCode q v xs (.refl _) (.refl _)).symmEq))

def shiftChallenge (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs challengeCode.p challengeLift.p :=
  cons (challenge sc e) (cons (lawLift 0 1 2 sc e) (empty xs))

def liftForward (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs forwardCode.p liftedForward.p :=
  cons (member xs (raises 0) (raises 1))
    (cons (negP (bothP (member xs (raises 0) (raises 2)) (argLift sc e)))
      (cons (lawLift 1 2 3 sc e) (empty xs)))

def liftReverse (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Shift Δ xs reverseOpenCode.p liftedReverse.p :=
  cons (member xs (raises 0) (raises 2)) (cons (argLift sc e)
    (cons (negP (member xs (raises 0) (raises 1))) (cons (lawLift 1 2 3 sc e) (empty xs))))

def openRaw (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.binary (Commute.targetRename instantiateIndex)
      (.app ((atom (.mem 0 3)).iff ((atom (.mem 0 4)).conj (arg 0 5))).neg.p xs) .zero)
      (.app (Source.Family.rawLeft.iff Source.Family.rawRight).neg.p xs)) :=
  renamed (readRaw sc e)

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
