import TimeTravelZF.BoundaryTableNestedBankRowCheck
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

namespace RowAnchor
open Ledger.Seal
open Travel.Birth (count)
def board (k : Nat) (labels b : Term n) := allRows k labels (snapshot k .zero b)

def replacePoint (e : Proof Δ (.eq x y)) (old : Proof Δ (valid k labels s x j)) :
    Proof Δ (valid k labels s y j) :=
  pack ((Proof.conjLeft old).eqTrans e) (.conjLeft (.conjRight old))
    (.conjLeft (.conjRight (.conjRight old))) (.conjRight (.conjRight (.conjRight old)))

def right (old : Proof Δ (board k labels b)) (hx : Proof Δ (inBoard k b x))
    (eq : Proof Δ (.eq (Merge.image k u x) y))
    (tag : Proof Δ (Ledger.tagged labels (snapshot k .zero (Merge.output k u b q)) y (Ledger.row j))) :
    Proof Δ (valid k labels (snapshot k .zero (Merge.output k u b q)) y j) := by
  let ar := Supply.archive k (.zero : Term n)
  have hy := Identity.onRight u q hx
  have rel := Projection.related (Prefix.Check.dotsEq ar _ _) (Prefix.Check.dotsEq ar _ _)
    hx hy (Identity.intro hx hy (Identity.copied u q hx))
  have oldTag := Ledger.moveTag (Ledger.reverse rel) (Ledger.reindexTag eq.symmEq tag)
  exact replacePoint eq (copy u q (obtainRow old (Prefix.Check.live ar hx) oldTag))

def kept (saved : Proof Δ (board k labels u)) (hy : Proof Δ (inBoard k u y))
    (tag : Proof Δ (Ledger.tagged labels (snapshot k .zero (Merge.output k u b q)) y (Ledger.row j))) :
    Proof Δ (valid k labels (snapshot k .zero (Merge.output k u b q)) y j) := by
  have live := Prefix.Check.live (Supply.archive k .zero) hy
  have rel := Ledger.Stay.rel (fun h => Saved.dotSlot b q h) live
  exact left b q (obtainRow saved live (Ledger.moveTag (Ledger.reverse rel) tag))

def paste (q : Term n) (saved : Proof Δ (board k labels u)) (old : Proof Δ (board k labels b)) :
    Proof Δ (board k labels (Merge.output k u b q)) := by
  refine build ?_
  intro A y live
  let s := snapshot k .zero (Merge.output k u b q)
  let B := Ledger.tagged labels s y (Ledger.row (height labels s y))
  have hy := replaceBound (Prefix.Check.countEq (Supply.archive k .zero) k _) (.refl _) live
  have hit : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  refine .impIntro (casesOf (Internal.compare y (width k u)) ?_ ?_)
  · have pre := Span.source (PRA.under _ (PRA.under B hy)) assumeEq
    exact right (PRA.under _ (PRA.under B (PRA.under A old))) (.conjLeft pre) (.conjRight pre) (PRA.under _ hit)
  · exact kept (PRA.under _ (PRA.under B (PRA.under A saved))) (PairRange.strictBound assumeEq)
      (PRA.under _ hit)

def pasteInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.imp (board k (.var 3) (.var 2))
      (.imp (board k (.var 3) (.var 1))
        (board k (.var 3) (Merge.output k (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (paste _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end RowAnchor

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
