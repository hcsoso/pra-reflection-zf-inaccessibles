import TimeTravelZF.BoundarySupplyBlock
import TimeTravelZF.BoundaryTableNestedRow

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


namespace Evidence

/-- A tagged point cannot occupy a permanent position. This also
covers the single point of a level-zero block. -/
def ordinary (pos : Proof Δ (inBoard k b x))
    (tag : Proof Δ (Ledger.tagged L (paged ar k b) x m)) :
    Proof Δ (Internal.lower x (.numeral k)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) assumeEq ?_
  let A := upper x (.numeral k)
  have lt : Proof (A :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
  have pt := Projection.pointOf (Prefix.Check.dotsEq ar k b) (PRA.under A pos)
  have flag := (mapOne .leftCode (pt.eqTrans (Projection.noDot (ordinaryNone b lt)))).eqTrans
    (pairFields.left _ _)
  exact .absurd (.impElim (.succNotZero .zero) (flag.symmEq.eqTrans (PRA.under A (.conjLeft tag))))

def start (rows : Proof Δ (Ledger.Block.valid L (paged ar k b) d j)) :
    Proof Δ (Internal.lower d (.numeral k)) := by
  have atZero := Ledger.Block.read rows (fitOfGap (zeroAdd _))
  have pos := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Proof.conjLeft atZero)
  exact replaceBound (addZero d) (.refl _) (ordinary pos (.conjRight atZero))

def chain (u q : Term n) (old : Proof Δ (Ledger.Chain.valid L (paged ar k b) x j)) :
    Proof Δ (Ledger.Chain.valid L (state k ar u b q) (.binary sendCode x (Merge.count u)) j) := by
  have rows := Proof.conjRight (Proof.conjRight old)
  exact Ledger.Chain.make ((Atomic.sendHead _ _).eqTrans (.conjLeft old))
    (Ledger.sendTrace _ (.conjLeft old) (.conjLeft (.conjRight old)))
    (Paste.block u q (start rows) rows)

def same (ar u q : Term n) (pos : Proof Δ (inBoard k b x)) :
    Proof Δ (Ledger.related (paged ar k b) x (state k ar u b q) (image k u x)) := by
  have hy := moved u q pos
  exact Projection.related (Prefix.Check.dotsEq ar _ _) (Prefix.Check.dotsEq ar _ _)
    pos hy (Identity.intro pos hy (Identity.copied u q pos))

def subject (u q : Term n) (old : Proof Δ (Ledger.Subject.valid L (paged ar k b) i x j)) :
    Proof Δ (Ledger.Subject.valid L (state k ar u b q) (image k u i)
      (.binary sendCode x (Merge.count u)) j) := by
  have first := Proof.conjLeft old
  have pos := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Proof.conjLeft (Proof.conjRight old))
  have top := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Ledger.Chain.topLive first)
  have shift := Permanent.shifted (Merge.count u) (ordinary top (Ledger.Chain.atTop first))
  have eq := shift.eqTrans (Ledger.Subject.shiftTop (Merge.count u) first).symmEq
  exact .conjIntro (chain u q first) (.conjIntro (Prefix.Check.live ar (moved u q pos))
    (Ledger.transitive (Ledger.reverse (same ar u q pos)) (Ledger.transitive (.conjRight (.conjRight old))
      (Ledger.transitive (same ar u q top) (Ledger.reflex _ eq)))))

def payload (u q : Term n) (old : Proof Δ (Ledger.Payload.valid L (paged ar k b) i x)) :
    Proof Δ (Ledger.Payload.valid L (state k ar u b q) (image k u i) (.binary sendCode x (Merge.count u))) :=
  .conjIntro ((Atomic.sendHead _ _).eqTrans (.conjLeft old))
    (Ledger.Subject.change (.refl _) (Ledger.sendChain _ (.conjLeft old)) (Ledger.sendLevel _ (.conjLeft old)).symmEq
      (subject u q (.conjRight old)))

def member (u q : Term n) (pos : Proof Δ (inBoard k b j))
    (old : Proof Δ (Ledger.Member.valid L (paged ar k b) i j x)) :
    Proof Δ (Ledger.Member.valid L (state k ar u b q) (image k u i) (image k u j)
      (.binary sendCode x (Merge.count u))) := by
  have eq := same ar u q pos
  exact .conjIntro (Ledger.copyMember _ eq (.conjLeft old))
    (Ledger.Member.map (.conjLeft eq) (mapTwo getDefault (.refl _) (.conjRight eq))
      (.conjRight old) (fun h => payload u q h))

end Evidence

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
