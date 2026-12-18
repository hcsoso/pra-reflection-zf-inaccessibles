import TimeTravelZF.BoundaryBankSeed
import TimeTravelZF.TripAgreementProofTreeDepthLedgerEdge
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

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

open Travel.Agreement.ProofTree.Depth.Ledger (bank)

def two : Term n := .numeral 2
def three : Term n := .numeral 3

/-- Only inserts use their label. The two preceding entries are roofs. -/
def blanks : Term n := savedPage (savedPage .zero .zero) .zero
def labels : Term n := savedPage blanks bank

def tickTwo (x y : Term n) :
    Proof Δ (.eq (size (savedPage (savedPage .zero x) y)) two) :=
  (Target.appendSize _ _).eqTrans
    (mapOne .succ ((Target.appendSize _ _).eqTrans (mapOne .succ sizeNil)))

def tagged : Proof Δ (Travel.slot labels two bank) :=
  (mapTwo Lists.lookup (.refl _) (tickTwo .zero .zero).symmEq).eqTrans (Series.pageLast _ _)

def length : Proof Δ (.eq (size labels) three) :=
  (Target.appendSize _ _).eqTrans (mapOne .succ (tickTwo _ _))

def logSize (k : Nat) (N : Term n) : Proof Δ (.eq (size (log k N)) (size labels)) :=
  ((Target.appendSize _ _).eqTrans (mapOne .succ (tickTwo _ _))).eqTrans length.symmEq

def insertEdge (N p c : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (mem (down (afterBirth k N p b c (insertLabel k b x))) (pair x (width k b))) := by
  let ys := args b x
  have w := unaryComp (Δ := Δ) (Machine.width k) (.proj 0) ys (.equation (.proj 0 ys))
  have edge := binaryComp .pairCode (.proj 1) _ ys (.equation (.proj 1 ys)) w
  have edges := binaryComp .nodeCode _ (Machine.fromSlot.apply₂ (Machine.tops k)
    ((Machine.width k).apply₁ (.proj 0))) ys edge (.refl _)
  exact downBirth N p c (level k b x) .zero (withinNext hx) (withinSelf _)
    (catRight _ (changeMem edges (memHead _ _)))

def wLevel (k : Nat) (N : Term n) :
    Proof Δ (.eq (level k (before k N) (.numeral (k+1))) .zero) :=
  (mapTwo (Machine.level k) (.refl _) (firstWidth k N .zero).symmEq).eqTrans
    (bornLevel _ _ _ _ _ _ _ _)

def wDot (k : Nat) (N : Term n) :=
  dot .zero .one .one (.unary .succ N) (indices (.numeral (k+1)))

def iDot (k : Nat) (N : Term n) :=
  dot .zero .zero two (.unary .succ N) (indices (.numeral (k+2)))

def wHit (k : Nat) (N : Term n) :
    Proof Δ (Return.ordinary k (board k N) (.numeral (k+1)) (wDot k N)) := by
  have w := firstWidth (Δ := Δ) k N .zero
  have time := (Target.appendSize (Δ := Δ) .zero (opening k N)).eqTrans (mapOne .succ sizeNil)
  apply Return.old
  exact (mapTwo (Machine.ordinary k) (.refl _) w.symmEq).eqTrans
    ((born _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode time (mapTwo .pairCode (.refl _)
        (mapOne Lists.indices w)))))))

def iHit (k : Nat) (N : Term n) :
    Proof Δ (Return.ordinary k (board k N) (.numeral (k+2)) (iDot k N)) := by
  have w := secondWidth (Δ := Δ) k N .zero
  exact (mapTwo (Machine.ordinary k) (.refl _) w.symmEq).eqTrans
    ((born _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (mapTwo .pairCode (wLevel k N)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (tickTwo _ _) (mapTwo .pairCode (.refl _)
        (mapOne Lists.indices w)))))))

def xw (k : Nat) (N : Term n) :
    Proof Δ (mem (down (board k N)) (pair (.numeral k) (.numeral (k+1)))) := by
  have hx : Proof Δ (inBoard k (before k N) (.numeral k)) :=
    replaceBound (secondWidth _ _ _).symmEq (.refl _) (Raise.numeralLe (k+1) (k+2) (by omega))
  apply Permanent.preserve _ _ _ _ _ _ hx (atW k N)
  exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode (openingWidth k N).symmEq
    (firstWidth k N .zero).symmEq)).eqTrans (Series.adjacent (l := 0) (h := 2) k
      (.unary .succ N) .zero (opening k N) .zero (by decide))

def wi (k : Nat) (N : Term n) :
    Proof Δ (mem (down (board k N)) (pair (.numeral (k+1)) (.numeral (k+2)))) :=
  (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) (secondWidth k N .zero).symmEq)).eqTrans
    (insertEdge _ _ _ (atW k N))

def below (N : Term n) (h : Proof Δ (slotBound k j)) :
    Proof Δ (mem (down (board k N)) (pair (.numeral (k+2)) j)) :=
  (mapTwo Lists.member (.refl _) (mapTwo .pairCode (secondWidth k N .zero).symmEq (.refl _))).eqTrans
    (newBelow _ _ _ _ _ _ h (replaceBound (.refl _) (wLevel k N).symmEq (fitOfGap (zeroAdd _))))

end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
