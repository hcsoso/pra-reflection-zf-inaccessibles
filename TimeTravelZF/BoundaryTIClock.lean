import TimeTravelZF.BoundaryTIUniversal
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

namespace Countdown
open HistoryInduction (Family member more progressive nonempty)
open Merge Generate.Command
set_option maxHeartbeats 550000

/-- Choose the budget one larger than the proposed counterexample.
The initial draw leaves exactly that many units of fuel. -/
def result (k : Nat) (b h : Term n) := resultAt k (.unary .succ b) h
def boardAt (k : Nat) (b h : Term n) := snd (.unary .pred (result k b h))
def count (k : Nat) (b h : Term n) := Frame.fuel (boardAt k b h)
def live (k : Nat) (b h : Term n) :=
  Formula.eq (result k b h) (.unary .succ (.unary .pred (result k b h)))
def legalAt (k : Nat) (b h : Term n) :=
  Formula.eq (.binary (Machine.legality k) (.unary .succ b) h) .one

def readBack {v : Term n} (e : Proof Δ (.eq (result k b h) (.unary .succ (pair p v)))) :
    Proof Δ (.eq (boardAt k b h) v) :=
  (mapOne .rightCode ((mapOne .pred e).eqTrans (predSucc _))).eqTrans (pairFields.right _ _)

def facts {v : Term n} (e : Proof Δ (.eq (result k b h) (.unary .succ (pair p v))))
    (ctl : Proof Δ (.eq (controls v) (pair c x))) :
    Proof Δ (.conj (legalAt k b h) (.conj (live k b h) (.eq (count k b h) c))) := by
  have data := readBack e
  have co := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode data))
  exact .conjIntro (Permanent.legal e) (.conjIntro
    (e.eqTrans (mapOne .succ ((mapOne .pred e).eqTrans (predSucc _)).symmEq))
    ((mapOne .leftCode (co.eqTrans ctl)).eqTrans (pairFields.left _ _)))

def seed (k : Nat) (b : Term n) :
    let t := Permanent.tape k .zero
    Proof Δ (.conj (legalAt k b t) (.conj (live k b t) (.eq (count k b t) b))) := by
  have eq := openingResult (Δ := Δ) (k := k) b (fitOfGap (zeroAdd _))
  exact facts eq (batchPaid k (.unary .succ b) .zero .zero (Permanent.table k (.unary .succ b))
    .zero b .zero .zero 2)

def step (old : Proof Δ (live k b h)) (pos : Proof Δ (nonzeroTerm (count k b h))) :
    let t := request k h .zero
    Proof Δ (.conj (legalAt k b t)
      (.conj (live k b t) (.eq (count k b t) (.unary .pred (count k b h))))) := by
  let s := Term.unary .pred (result k b h)
  let v := boardAt k b h
  have split := (PairRange.allPairs (Δ := Δ) s).symmEq.eqTrans
    (mapTwo .pairCode (.refl _) (Frame.paid (b := v) pos))
  have prev := old.eqTrans (mapOne .succ split)
  have drawn := drawOne (k := k) (N := .unary .succ b) (t := h) prev
    (roofPlan (k := k) _ (fitOfGap (zeroAdd _)))
  exact facts drawn ((controlEq (afterEq _ _ _ _ _ _ _ _)).eqTrans (controlEq (.refl _)))

end Countdown

end TimeTravelZF.Inaccessible.Induction
