import TimeTravelZF.BoundaryCollectionReturn
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Travel.Inputs Travel.Inputs.Archive Travel.Birth Zero.PR

def boardDots (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (fst (output k u b q)) (combined k u b q)) :=
  (mapOne .leftCode (outputEq _ _ _ _)).eqTrans (pairFields.left _ _)

def leftOrdinary (b q : Term n) (hit : Proof Δ (Return.ordinary k u x a)) :
    Proof Δ (Return.ordinary k (output k u b q) x a) := by
  have le := ordinaryBound hit
  have src := (Return.readEq u le).symmEq.eqTrans hit
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup (boardDots _ _ _ _)
    (.refl _)).eqTrans (Travel.Birth.old _ src))

/-- Permanent positions precede both lists of ordinary positions. -/
def indexEq (u : Term n) (le : Proof Δ (Internal.lower x (.numeral k))) :
    Proof Δ (.eq (image k u x)
      (plus (.numeral k) (plus (count u) (.binary .sub x (.numeral k))))) :=
  (shifted (count u) le).eqTrans ((mapTwo .add (.refl _) le.symmEq).eqTrans
    ((addAssoc _ _ _).symmEq.eqTrans ((mapTwo .add (addComm _ _) (.refl _)).eqTrans
      (addAssoc _ _ _))))

def rightOrdinary (u q : Term n) (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (Return.ordinary k (output k u b q) (image k u x)
      (.binary (Machine.Trip.carry k) a (limits u q))) := by
  have le := ordinaryBound hit
  have src := (Return.readEq b le).symmEq.eqTrans hit
  have idx := indexEq u le
  have sub := (mapTwo .sub idx (.refl (.numeral k))).eqTrans (cancelFirst _ _)
  have read := (Return.readEq (output k u b q) (fitOfGap idx.symmEq)).eqTrans
    (mapTwo Lists.lookup (boardDots _ _ _ _) sub)
  have tail := lookupSame (suffixLaw.prove (Δ := Δ) suffixRules (fst u)
    (mapped (Machine.Trip.carry k) (fst b) (limits u q)) (.binary .sub x (.numeral k)))
  exact read.eqTrans (tail.eqTrans (mappedSlot (Machine.Trip.carry k) (limits u q) src))

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
