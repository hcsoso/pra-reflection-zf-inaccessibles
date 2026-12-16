import TimeTravelZF.ReplaceSlots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

variable (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
include sc e

def output (t : Change s c j l m σ) (i r : Nat) :
    On Δ xs s c j (outputP i r (l+1)).p (outputP (σ i) (σ r) (m+1)).p :=
  Witness.exP (Witness.bothP (member xs (t.below.index 0) (t.below.index (r+1)))
    (move t.below 0 (i+1) sc e))

def hit (t : Change s c j l m σ) (i r : Nat) :
    On Δ xs s c j (hitP i r l).p (hitP (σ i) (σ r) m).p :=
  Witness.exP (Witness.bothP (raw xs (t.below.index 0) (t.below.index (i+1)))
    (move t.below (r+1) 0 sc e))

def collect (t : Change s c j l m σ) (i r : Nat) :
    On Δ xs s c j (boundP i r l).p (boundP (σ i) (σ r) m).p :=
  Witness.negP (Witness.exP (Witness.bothP (raw xs (t.below.index 0) (t.below.index (r+1)))
    (Witness.bothP (Witness.exP (move t.below.below 1 0 sc e))
      (Witness.negP (hit sc e t.below (i+1) 0)))))

def functionLaw (t : Change s c j l m σ) (i : Nat) :
    On Δ xs s c j (functionalP i (l+1)).p (functionalP (σ i) (m+1)).p :=
  all (Witness.impP (member xs (t.below.index 0) (t.below.index (i+1)))
    (Witness.exP (Witness.bothP (move t.below.below 1 0 sc e)
      (all (Witness.impP (move t.below.below.below 2 0 sc e)
        (same t.below.below.below xs 0 1))))))

def imageLaw (t : Change s c j l m σ) (i : Nat) :
    On Δ xs s (c+1) j (Source.Family.imageP i (l+1)).p
      (Source.Family.imageP (σ i) (m+1)).p :=
  all (Witness.iffP (member xs (t.below.below.index 0) (t.below.below.index 1))
    (output sc e t.below.below 0 (i+2)))

def first (l : Nat) :
    Shift Δ xs (C (functionalP l (l+1)).p (Source.Schema.single (Source.Family.imageP l (l+1)).ex.neg.p))
      (C (functionalP (l+1) (l+2)).p (Source.Schema.single (Source.Family.imageP (l+1) (l+2)).ex.neg.p)) :=
  Witness.cons (functionLaw sc e (lifting l) l)
    (Witness.cons (Witness.negP (Witness.exP (imageLaw sc e (lifting l) l))) (Witness.empty xs))

def second :
    Shift Δ xs Source.Family.secondCode.p Source.Family.secondShift.p :=
  Witness.cons (collect sc e (lifting 1) 0 1) (first sc e 1)

def filterLift : On Δ xs liftIndex 0 0 filterP.ex.p Source.Family.filterLift.p :=
  Witness.exP (all (Witness.iffP (member xs (Witness.holds 1) Separate.fixedOne)
    (Witness.bothP (member xs (Witness.holds 1) Separate.raiseTwo)
      (output sc e (lifting 1).below.below 0 3))))

def openImage : On Δ xs instantiateIndex 0 0 (Source.Family.imageP 2 3).p
    (Source.Family.imageP 1 2).p :=
  all (Witness.iffP (member xs ((opening 1 0).below.index 0) ((opening 1 0).below.index 1))
    (output sc e (opening 2 0).below 0 4))

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
