import TimeTravelZF.WitnessPrograms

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

def argLift (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs liftIndex 0 0 (arg 0 3).p (arg 1 4).p :=
  change (Transfer.arg 0 3 sc e) (Transfer.arg 1 4 sc e)
    (fuse (Fusion.shift 0 3) (Transfer.selectBound (i := 0) (m := 3) (by decide)) sc)

def argBelow (m : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs liftIndex 1 0 (arg 0 (m+1)).p (arg 0 (m+2)).p :=
  change (Transfer.arg _ _ sc e) (Transfer.arg _ _ sc e)
    (fuse (Fusion.protect 0 m) (Transfer.selectBound (i := 0) (m := m+1) (Nat.zero_le _)) sc)

def argOpen (m : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs instantiateIndex 0 0 (arg 0 (m+1)).p (arg 0 m).p :=
  change (Transfer.arg _ _ sc e) (Transfer.arg _ _ sc e)
    (fuse (Fusion.pop m 0) (Transfer.selectBound (i := 0) (m := m+1) (Nat.zero_le _)) sc)

def lawLift (i l m : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs liftIndex 0 0 (lawP i l m).p (lawP (i+1) (l+1) (m+1)).p :=
  negP (exP (negP (iffP (raw xs (holds 0) (raisesUnder i))
    (bothP (raw xs (holds 0) (raisesUnder l)) (argBelow m sc e)))))

def readRaw (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs instantiateIndex 0 0
      (fixed 8 (equiv (atom (.mem 0 3)).p (both (atom (.mem 0 4)).p (arg 0 5).p)))
      (fixed 8 (equiv (atom (.mem 0 2)).p (both (atom (.mem 0 3)).p (arg 0 4).p))) :=
  negP (iffP (raw xs popHead (popped 2)) (bothP (raw xs popHead (popped 3)) (argOpen 4 sc e)))

def challenge (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs liftIndex 0 0 Source.Family.comparisonP.neg.ex.p
      ((atom (belongsAt 0 2)).iff (testP 3 0 4)).neg.ex.p :=
  exP (negP (iffP (member xs (holds 0) (raisesUnder 0))
    (bothP (member xs (holds 0) (raisesUnder 1)) (argBelow 2 sc e))))

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
