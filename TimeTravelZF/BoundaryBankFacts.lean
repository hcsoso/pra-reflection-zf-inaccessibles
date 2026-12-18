import TimeTravelZF.BoundaryBankInsert
import TimeTravelZF.BoundaryChoiceReserve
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

/-- Physical witnesses of the bank and the permanent chain. The point
labels are indexed by birth time, not by the current board width. -/
structure Facts (Δ : List (Formula n)) (k : Nat) (N b : Term n) where
  hx : Proof Δ (inBoard k b (.numeral k))
  hw : Proof Δ (inBoard k b (.numeral (k+1)))
  hi : Proof Δ (inBoard k b (.numeral (k+2)))
  roof : Proof Δ (Return.ordinary k b (.numeral (k+1)) (wDot k N))
  insert : Proof Δ (Return.ordinary k b (.numeral (k+2)) (iDot k N))
  first : Proof Δ (mem (down b) (pair (.numeral k) (.numeral (k+1))))
  last : Proof Δ (mem (down b) (pair (.numeral (k+1)) (.numeral (k+2))))
  low : ∀ {j : Term n}, Proof Δ (slotBound k j) →
    Proof Δ (mem (down b) (pair (.numeral (k+2)) j))
  chain : ∀ {j x : Term n}, Proof Δ (slotBound k j) →
    Proof Δ (Internal.lower j (.unary .succ x)) → Proof Δ (mem (down b) (pair x j))

def initial (k : Nat) (N : Term n) : Facts Δ k N (board k N) where
  hx := replaceBound (sizeEq _ _).symmEq (.refl _) (Raise.numeralLe (k+1) (k+3) (by omega))
  hw := replaceBound (sizeEq _ _).symmEq (.refl _) (Raise.numeralLe (k+2) (k+3) (by omega))
  hi := replaceBound (sizeEq _ _).symmEq (.refl _) (withinSelf (.numeral (k+3)))
  roof := wHit _ _
  insert := iHit _ _
  first := xw _ _
  last := wi _ _
  low := below N
  chain := fun h lt => chainAfter _ _ _ _ _ _ _ h lt

namespace Facts
variable (old : Facts Δ k N b)
include old

def transfer (ds : Proof Δ (.eq (fst t) (fst b))) (gr : Proof Δ (.eq (down t) (down b))) :
    Facts Δ k N t := by
  have w := (Permanent.widthEq (Δ := Δ) k t).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size ds)).eqTrans (Permanent.widthEq _ _).symmEq)
  have move {x a : Term n} (hit : Proof Δ (Return.ordinary k b x a)) :
      Proof Δ (Return.ordinary k t x a) := by
    have le := ordinaryBound hit
    exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans hit))
  exact ⟨replaceBound w.symmEq (.refl _) old.hx, replaceBound w.symmEq (.refl _) old.hw,
    replaceBound w.symmEq (.refl _) old.hi, move old.roof, move old.insert,
    changeMem gr old.first, changeMem gr old.last, fun h => changeMem gr (old.low h),
    fun h lt => changeMem gr (old.chain h lt)⟩

def change (eq : Proof Δ (.eq t b)) : Facts Δ k N t :=
  old.transfer (mapOne .leftCode eq) (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq)))

def debit : Facts Δ k N (Command.debit b) :=
  old.transfer (pairFields.left _ _) (mapOne .rightCode (leftField (pairFields.right _ _)))

def birth (M p c i f e : Term n) :
    Facts Δ k N (afterBirth k M p b c (tag i f e)) where
  hx := Reserve.after _ _ _ _ _ _ old.hx
  hw := Reserve.after _ _ _ _ _ _ old.hw
  hi := Reserve.after _ _ _ _ _ _ old.hi
  roof := Return.old _ _ _ _ _ _ old.roof
  insert := Return.old _ _ _ _ _ _ old.insert
  first := Permanent.preserve _ _ _ _ _ _ old.hx old.hw old.first
  last := Permanent.preserve _ _ _ _ _ _ old.hw old.hi old.last
  low := fun h => Permanent.preserve _ _ _ _ _ _ old.hi (within _ h) (old.low h)
  chain := fun h lt => chainAfter _ _ _ _ _ _ _ h lt

def batch (M p i : Term n) (len : Nat) : Facts Δ k N (Series.body k M p b i len) := by
  induction len with
  | zero => exact old
  | succ h ih => exact ih.birth _ _ _ _ _ _

end Facts

def baseFacts (k : Nat) (c a : Term n) :
    Facts Δ k (amount c) (header (root k c a)).base := by
  have F := readRoot (Δ := Δ) k c a
  exact (initial k (amount c)).transfer ((pairFields.left _ _).eqTrans F.dots)
    (mapOne .rightCode ((leftField (pairFields.right _ _)).eqTrans F.graph))

def stageFacts (k : Nat) (c a : Term n) (len : Nat) :
    let cfg := header (root k c a)
    Facts Δ k (amount c) (Series.body k cfg.budget cfg.archive cfg.base cfg.height len) :=
  (baseFacts k c a).batch _ _ _ len

def seedFacts (k : Nat) (driver : Program 3) (c a : Term n) :
    Facts Δ k (amount c) (here k driver (root k c a) .zero).board := by
  have eq := (zeroEq (Δ := Δ) k (compile k driver) (root k c a)).eqTrans (seedEq _ _ _)
  exact (stageFacts k c a 4).change (rightField (leftField (leftField eq)))

def liveFacts (k : Nat) (rest : Program 3) (p : Term n) :
    Facts Δ k (amount (.unary (SourceBudget.fuel k) p))
      (here k (SourceBudget.leading rest) (SourceBudget.input k p) .one).board := by
  let driver := SourceBudget.leading rest
  let g := SourceBudget.input k p
  let b := (here k driver g .zero).board
  have pos := Ordinary.live (Proof.conjLeft (SourceBudget.startFunds (Δ := Δ) k driver p))
  have plan := roofPlan (k := k) (Δ := Δ) (Command.debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have cmd : Proof Δ (.eq (inputAt k driver g .zero) (askDraw (Permanent.roof .zero))) :=
    SourceBudget.firstCommand rest _ _
  have out := Command.draw (.conjLeft (Launch.begin _ _ _ _)) cmd (Frame.paid pos) plan
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight out)))
  exact ((seedFacts k driver _ p).debit.birth _ _ _ _ _ _).change eq

end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
