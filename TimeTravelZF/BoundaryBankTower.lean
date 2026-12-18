import TimeTravelZF.BoundaryBankTable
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

def value (k : Nat) (N b L : Term n) :=
  let X := Term.numeral (n := n) k
  let W := Term.numeral (n := n) (k+1)
  let I := Term.numeral (n := n) (k+2)
  Formula.conj (inBoard k b X)
    (.conj (inBoard k b W)
    (.conj (inBoard k b I)
    (.conj (Return.ordinary k b W (wDot k N))
    (.conj (.eq (.binary (Machine.roof k) b W) .one)
    (.conj (Return.ordinary k b I (iDot k N))
    (.conj (Travel.slot L two bank)
    (.conj (mem (down b) (pair X W)) (mem (down b) (pair W I)))))))))

def node (k : Nat) (b j : Term n) :=
  let I := Term.numeral (n := n) (k+2)
  Formula.conj (.eq (.binary (Machine.roof k) b j) .one)
    (.conj (Frame.inside k b I j) (mem (down b) (pair I j)))

/-- The outer witness is the largest boundary. Every recursive witness
is the preceding boundary. At zero boundaries only the bank remains. -/
def chain (k : Nat) (b : Term n) : Nat → Formula n
  | 0 => .eq .zero .zero
  | 1 => node k b .zero
  | h+2 => .conj (node k b (.numeral (h+1)))
      (.conj (mem (down b) (pair (.numeral h) (.numeral (h+1)))) (chain k b (h+1)))

def geometry (k : Nat) (N b L : Term n) :=
  Formula.conj (value k N b L) (chain k b k)

namespace Facts
variable (old : Facts Δ k N b)
include old

def atNode (h : Proof Δ (slotBound k j)) : Proof Δ (node k b j) := by
  have level := (rawLevel old.insert).eqTrans (pairFields.left _ _)
  exact .conjIntro (roofAt b h) (.conjIntro (.conjIntro h (.conjIntro old.hi
    (replaceBound (.refl _) level.symmEq (fitOfGap (zeroAdd _))))) (old.low h))

def tower (len : Nat) (bound : len ≤ k) : Proof Δ (BankSeed.chain k b len) := by
  induction len with
  | zero => exact .refl _
  | succ h ih =>
    have slot : Proof Δ (slotBound k (.numeral h)) := Raise.numeralLe (h+1) k bound
    cases h with
    | zero => exact old.atNode slot
    | succ h =>
      exact .conjIntro (old.atNode slot) (.conjIntro
        (old.chain slot (withinSelf (.numeral (h+1)))) (ih (by omega)))

def give (label : Proof Δ (Travel.slot L two bank)) : Proof Δ (geometry k N b L) :=
  .conjIntro (.conjIntro old.hx (.conjIntro old.hw (.conjIntro old.hi
    (.conjIntro old.roof (.conjIntro (ordinaryRoof old.roof)
    (.conjIntro old.insert (.conjIntro label (.conjIntro old.first old.last))))))))
    (old.tower k (Nat.le_refl _))

end Facts

def positions (k : Nat) (rest : Program 3) (p : Term n) :=
  let g := SourceBudget.input k p
  let row := here k (SourceBudget.leading rest) g .one
  let N := amount (.unary (SourceBudget.fuel k) p)
  let saved := SourceBudget.page k g
  let table := pad labels 5
  Formula.conj (aligned table row.log)
    (.conj (SourceBudget.saved k g row)
    (.conj (geometry k N saved table) (geometry k N row.board table)))

def both (k : Nat) (rest : Program 3) (p : Term n) : Proof Δ (positions k rest p) := by
  have labelsOk := alignLive (Δ := Δ) k rest p
  have saved := stageFacts (Δ := Δ) k (Term.unary (SourceBudget.fuel k) p) p 3
  have live := liveFacts (Δ := Δ) k rest p
  exact .conjIntro labelsOk (.conjIntro (.conjLeft (SourceBudget.linked _ _ _))
    (.conjIntro (saved.give (.conjRight labelsOk)) (live.give (.conjRight labelsOk))))

def bothInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (positions k rest (.var 0))) := .allIntro (both _ _ _)

def cutInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute (k+1)) (.var 0)) .one)
      (.conj (SourceBudget.split k rest (.var 0)) (positions (k+1) rest (.var 0))))) :=
  .allIntro (.impIntro (.conjIntro (SourceBudget.splitProof rest
    (Theory.Compile.refutationValid _ assumeEq)) (both _ _ _)))

end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
