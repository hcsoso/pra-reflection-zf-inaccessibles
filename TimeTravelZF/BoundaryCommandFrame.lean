import TimeTravelZF.BoundaryCommandScope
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

namespace Frame
variable {driver : Program 3}

def fuel (b : Term n) := fst (controls b)

def unpack (b : Term n) :
    Proof Δ (.eq b (Target.body (fst b) (parts b) (companions b) (controls b))) :=
  ((mapTwo .pairCode (.refl _) ((mapTwo .pairCode (.refl _) (PairRange.allPairs _)).eqTrans
    (PairRange.allPairs _))).eqTrans (PairRange.allPairs _)).symmEq

def paid (live : Proof Δ (nonzeroTerm (fuel b))) :
    Proof Δ (.eq b (chargedBody (fst b) (parts b) (companions b)
      (.unary .succ (charge b)) (pointer b))) := by
  have eq := Proof.impElim (zeroCases _) live
  have ctl := (PairRange.allPairs (controls b)).symmEq.eqTrans (mapTwo .pairCode eq (.refl _))
  exact (unpack b).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) ctl)))

def debitWidth (k : Nat) (b : Term n) :
    Proof Δ (.eq (width k (debit b)) (width k b)) :=
  (widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size (pairFields.left _ _))).eqTrans
    (widthEq _ _).symmEq)

/-- A debit changes the control register only. A draw then appends a
single record, preserving every earlier ordinary coordinate. -/
def debitSlot (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (Return.ordinary k (debit b) x a) := by
  have le := ordinaryBound hit
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans
    ((Return.readEq _ le).symmEq.eqTrans hit))

def birthSlot (N p c j f e : Term n) (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (Return.ordinary k (afterBirth k N p b c (tag j f e)) x a) := by
  have le := ordinaryBound hit
  have src := (Return.readEq b le).symmEq.eqTrans hit
  have ds := (sameDots (Δ := Δ) k N p b c j f e).eqTrans (appendEq _ _ _ _ _ _ _ _)
  exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
    (Travel.Birth.old _ src))

def levelOfPrefix (hx : Proof Δ (inBoard k b x))
    (keep : ∀ {Δ' : List (Formula n)} {a : Term n},
      Proof Δ' (Return.ordinary k b x a) → Proof Δ' (Return.ordinary k t x a)) :
    Proof Δ (.eq (level k t x) (level k b x)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (rawLevel (keep hit)).eqTrans (rawLevel hit).symmEq
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (levelAt _ lt).eqTrans (levelAt _ lt).symmEq

def debitLevel (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (level k (debit b) x) (level k b x)) :=
  levelOfPrefix hx debitSlot

def past (k : Nat) (N p b j f e : Term n) :=
  afterBirth k N p (debit b) .zero (tag j f e)

def pastWidth (k : Nat) (N p b j f e : Term n) :
    Proof Δ (.eq (width k (past k N p b j f e)) (.unary .succ (width k b))) :=
  (widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (debitWidth _ _))

def pastLevel (N p j f e : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (level k (past k N p b j f e) x) (level k b x)) :=
  levelOfPrefix hx (fun hit => birthSlot N p .zero j f e (debitSlot hit))

def pastControls (k : Nat) (N p b j f e : Term n) :
    Proof Δ (.eq (controls (past k N p b j f e)) (pair (charge b) (pointer b))) :=
  (controlEq (afterEq _ _ _ _ _ _ _ _)).eqTrans (controlEq (.refl _))

def freshLevel (k : Nat) (N p b j f e : Term n) :
    Proof Δ (.eq (level k (past k N p b j f e) (width k b)) j) :=
  (mapTwo (Machine.level k) (.refl _) (debitWidth _ _).symmEq).eqTrans
    (bornLevel _ _ _ _ _ _ _ _)

end Frame
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
