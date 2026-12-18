import TimeTravelZF.BoundarySupplyEdges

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

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}


def offset (u d : Term n) := plus (Merge.count u) d

def pointEq (u i : Term n) (start : Proof Δ (Internal.lower d (.numeral k))) :
    Proof Δ (.eq (image k u (plus d i)) (plus (offset u d) i)) :=
  (Permanent.shifted (Merge.count u) (extendBound (fitOfGap (.refl (plus d i))) start)).eqTrans
    (addAssoc _ _ _).symmEq

def entry (u q : Term n) (start : Proof Δ (Internal.lower d (.numeral k)))
    (old : Proof Δ (Ledger.Block.entry L (paged ar k b) d i)) :
    Proof Δ (Ledger.Block.entry L (state k ar u b q) (offset u d) i) := by
  have hx := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Proof.conjLeft old)
  have eq := pointEq u i start
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ eq)
    (Prefix.Check.live ar (moved u q hx)))
    (Ledger.reindexTag eq (copyTag u q hx (.conjRight old)))

def block (u q : Term n) (start : Proof Δ (Internal.lower d (.numeral k)))
    (old : Proof Δ (Ledger.Block.valid L (paged ar k b) d j)) :
    Proof Δ (Ledger.Block.valid L (state k ar u b q) (offset u d) j) :=
  Inputs.certify (.impIntro (Ledger.Block.give (entry u q (PRA.under _ start)
    (Ledger.Block.read (PRA.under _ old) (Ordinary.spend (.refl _) assumeEq)))))

def step (u q : Term n) (start : Proof Δ (Internal.lower d (.numeral k)))
    (old : Proof Δ (Steps.entry (paged ar k b) d i)) :
    Proof Δ (Steps.entry (state k ar u b q) (offset u d) i) :=
  reindex (pointEq u i start) (pointEq u (.unary .succ i) start) (copyEdge u q old)

def steps (u q : Term n) (start : Proof Δ (Internal.lower d (.numeral k)))
    (old : Proof Δ (Steps.valid (paged ar k b) d j)) :
    Proof Δ (Steps.valid (state k ar u b q) (offset u d) j) :=
  Inputs.certify (.impIntro (Steps.give (step u q (PRA.under _ start)
    (Steps.read (PRA.under _ old) assumeEq))))

/-- At issuance the row begins at the old width. Subsequent copies need
only the lower bound given by the number of permanent slots. -/
def tracked (k : Nat) (L s d j v : Term n) :=
  Formula.conj (Internal.lower d (.numeral k))
    (.conj (Ledger.Block.valid L s d j)
    (.conj (Steps.valid s d j)
    (.conj (Ledger.tagged L s v Ledger.bank)
      (boundedEdge s (plus d j) v))))

def transfer (u q : Term n) (old : Proof Δ (tracked k L (paged ar k b) d j v)) :
    Proof Δ (tracked k L (state k ar u b q) (offset u d) j (image k u v)) := by
  have start := Proof.conjLeft old
  have rest := Proof.conjRight old
  have facts := Proof.conjRight (Proof.conjRight rest)
  have edge := Proof.conjRight facts
  have hv := replaceBound (Prefix.Check.countEq ar k b) (.refl _)
    (Proof.conjLeft (Proof.conjRight edge))
  have base := extendBound (fitOfGap (addComm d (Merge.count u))) start
  exact .conjIntro base (.conjIntro (block u q start (.conjLeft rest))
    (.conjIntro (steps u q start (.conjLeft (.conjRight rest)))
    (.conjIntro (copyTag u q hv (.conjLeft facts))
      (reindex (pointEq u j start) (.refl _) (copyEdge u q edge)))))

def physicalOf (eq : Proof Δ (.eq s (state k ar u b q))) : Proof Δ (Ledger.Floyd.physical s) :=
  Ledger.Floyd.physicalAt
    ((mapOne Lists.size (mapOne .leftCode (mapOne .rightCode eq))).eqTrans (sizeEq _ _ _ _ _))
    ((mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans (diagramEq _ _ _ _ _))

def diagOf (eq : Proof Δ (.eq s (state k ar u b q))) :
    Travel.Agreement.ProofTree.Depth.Diagonal Δ s :=
  Color.Checked.read (Color.Checked.move eq (Color.Checked.build (fun {_} => diagonal _ _ _ _ _)))

def read (eq : Proof Δ (.eq s (state k ar u b q))) (old : Proof Δ (tracked k L s d j v)) :
    Proof Δ (rowValue L s (plus d j) (Prefix.Check.trace d j) j) := by
  have rest := Proof.conjRight old
  have live := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight rest)))
  exact .conjIntro (Prefix.Check.subject (.conjLeft rest))
    (TraceOrder.pack (Script.Scan.tailEq _ _) (.conjLeft (.conjRight rest))
      (Ledger.Physical.forward (diagOf eq live)))

def bank (eq : Proof Δ (.eq s (state k ar u b q))) (old : Proof Δ (tracked k L s d j v)) :
    Proof Δ (Prefix.Check.bankReply L s d j v) := by
  have facts := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have tag := Proof.conjLeft facts
  have row := read eq old
  have member := Prefix.Check.intoBank tag (Proof.conjRight facts) row
  exact .conjIntro tag (.conjIntro row (.conjIntro member
    (.conjIntro (Prefix.Check.bankLevel _ _ _) (Prefix.Check.extractBank tag member))))

def earlier (i : Term n) (eq : Proof Δ (.eq s (state k ar u b q))) (old : Proof Δ (tracked k L s d j v)) :
    Proof Δ (Prefix.Check.lowerReply L s d j i) := by
  let lt := Internal.lower j (.unary .succ i)
  have row := read (PRA.under lt eq) (PRA.under lt old)
  have reply := Prefix.Check.chooseLower (physicalOf (PRA.under lt eq)) (diagOf (PRA.under lt eq)) row
    (assumeEq : Proof (lt :: Δ) lt)
  have member := Proof.conjLeft reply
  exact .impIntro (.conjIntro (Prefix.Check.selected _ assumeEq) (.conjIntro member
    (.conjIntro (.conjRight reply) (Prefix.Check.extractRow row member))))

end Paste
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
