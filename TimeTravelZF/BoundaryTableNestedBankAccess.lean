import TimeTravelZF.BoundaryTableNestedBankSpanRun
import TimeTravelZF.BoundaryTableNestedBankLabels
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


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace BankTrace

namespace Span
open Ledger (flagAt timeAt)
open Ledger.Facts (pt)

/-- The historical label is the only extra input needed to recover the
two supporting points of the particular object selected by the receiver. -/
def identify (h : Proof Δ (Ledger.Facts.supply L (snapshot k p b) y))
    (key : Proof Δ (.eq (timeAt (snapshot k p b) y) two)) :
    Proof Δ (marked k b y) := by
  have pos := replaceBound (Prefix.Check.countEq (Supply.archive k p) k b) (.refl _) (Proof.conjLeft h)
  have eq := (Prefix.Check.read .zero pos).eqTrans (Prefix.Check.read (Supply.archive k p) pos).symmEq
  exact .conjIntro pos (.conjIntro
    ((mapOne .leftCode eq).eqTrans (.conjLeft (.conjRight h)))
    ((mapOne .leftCode (mapOne .rightCode eq)).eqTrans key))

def alignedAt (eq : Proof Δ (.eq (tape k init emit decide (SourceBudget.input k a) i) L))
    (sync : Proof Δ (.eq (size L) (size (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).log))) :
    Proof Δ (BankSeed.aligned L (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).log) :=
  .conjIntro sync.symmEq (replaceSlot eq.symmEq (permanent _ _ _ _ _ _))

def channel (k : Nat) (pol : Program 3) (a i L y j M : Term n) :=
  let src := Batch.Mixed.now k pol (SourceBudget.input k a) i
  Formula.conj (inBoard k src.board (below (below y)))
    (result k M src.log src.board L (below (below y)) (below y) y j)

def send (j M : Term n)
    (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k (strategy k init emit decide))
      i (SourceBudget.input k a)))
    (eq : Proof Δ (.eq (tape k init emit decide (SourceBudget.input k a) i) L))
    (sync : Proof Δ (.eq (size L) (size (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).log)))
    (hit : Proof Δ (marked k (Batch.Mixed.now k (strategy k init emit decide)
      (SourceBudget.input k a) i).board y)) :
    Proof Δ (channel k (strategy k init emit decide) a i L y j M) := by
  have data := unpack (supportAt steps hit)
  exact .conjIntro data.hx (supplyRow M j data hit (alignedAt eq sync))

end Span

end BankTrace

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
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
