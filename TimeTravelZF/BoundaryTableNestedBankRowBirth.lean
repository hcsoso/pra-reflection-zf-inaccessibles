import TimeTravelZF.BoundaryTableNestedBankRowMove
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
open Travel.Birth (boundedEdge)

def atBirth (len : Proof Δ (.eq (size labels) (size p)))
    (hy : Proof Δ (inBoard k (afterBirth k N p b c (tag i f e)) (width k b)))
    (hit : Proof Δ (Ledger.tagged (Travel.snoc labels l) (Preserve.current k N p b c i f e)
      (width k b) (Ledger.row j))) : Proof Δ (.eq l (Ledger.row j)) := by
  have raw := Prefix.Check.ordinary (Supply.archive k (savedPage p b)) hy (Permanent.born k N p b c i f e)
  have tick := (leftField (rightField raw)).eqTrans len.symmEq
  have last := (mapTwo Lists.lookup (.refl (Travel.snoc labels l)) tick).eqTrans (Travel.Birth.last _ _)
  exact (Inputs.value last).symmEq.eqTrans (Inputs.value (.conjRight hit))

def previous (pos : Proof Δ (inBoard k b y))
    (old : Proof Δ (allRows k L (snapshot k p b)))
    (hit : Proof Δ (Ledger.tagged L (Preserve.current k N p b c i f e) y (Ledger.row j))) :
    Proof Δ (valid k L (Preserve.current k N p b c i f e) y j) := by
  have live := Prefix.Check.live (Supply.archive k p) pos
  have rel := Ledger.Stay.rel (fun h => Preserve.dotSlot N c i f e h) live
  have prior := obtainRow old live (Ledger.moveTag (Ledger.reverse rel) hit)
  exact transport (fun h => h) (fun h => Preserve.dotSlot N c i f e h)
    (fun h => Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.birthEdge
      N c i f e h) prior

def append (len : Proof Δ (.eq (size labels) (size p)))
    (old : Proof Δ (board k (Travel.snoc labels l) b))
    (fresh : ∀ {A B C : Formula n} {j : Term n}, Proof (C :: B :: A :: Δ) (.eq l (Ledger.row j)) →
      Proof (C :: B :: A :: Δ) (valid k (Travel.snoc labels l) (Preserve.current k N p b c i f e)
        (width k b) j)) :
    Proof Δ (board k (Travel.snoc labels l) (afterBirth k N p b c (tag i f e))) := by
  refine changeArchive (p := savedPage p b) .zero (build ?_)
  intro A y live
  let s := Preserve.current k N p b c i f e
  let L := Travel.snoc labels l
  let B := Ledger.tagged L s y (Ledger.row (height L s y))
  have hit : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have pos := replaceBound (Prefix.Check.countEq (Supply.archive k (savedPage p b)) k _) (.refl _) live
  refine .impIntro (casesOf (Internal.compare y (width k b)) ?_ ?_)
  · let C := Internal.lower y (width k b)
    have le := Travel.Birth.predLower (replaceBound (widthAfter k N p b c i f e) (.refl _) pos)
    have eq := (PairRange.antisymm (PRA.under C (PRA.under B (replaceBound (predSucc _) (.refl _) le))) assumeEq).symmEq
    have tag := Ledger.reindexTag eq (PRA.under C hit)
    have hx := replaceBound (.refl _) (mapOne .succ eq) (PRA.under C (PRA.under B pos))
    exact replacePoint eq.symmEq (fresh (atBirth (PRA.under C (PRA.under B (PRA.under A len))) hx tag))
  · exact previous (PairRange.strictBound assumeEq)
      (PRA.under _ (PRA.under B (PRA.under A (changeArchive p old)))) (PRA.under _ hit)

def numbered (len : Proof Δ (.eq (size labels) (size p)))
    (old : Proof Δ (board k (Travel.snoc labels (Ledger.row j)) b))
    (top : Proof Δ (valid k (Travel.snoc labels (Ledger.row j)) (Preserve.current k N p b c i f e)
      (width k b) j)) :
    Proof Δ (board k (Travel.snoc labels (Ledger.row j)) (afterBirth k N p b c (tag i f e))) := by
  refine append len old ?_
  intro A B C m eq
  have same := (Script.Scan.tailEq _ _).symmEq.eqTrans
    ((Ledger.tailEqOf eq).eqTrans (Script.Scan.tailEq _ _))
  exact changeHeight same (PRA.under C (PRA.under B (PRA.under A top)))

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
