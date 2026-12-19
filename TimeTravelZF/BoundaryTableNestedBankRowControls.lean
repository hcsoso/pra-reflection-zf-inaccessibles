import TimeTravelZF.BoundaryTableNestedBankRowRun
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
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge)
open Prefix.Check (project)

def sameWidth (k : Nat) (d g m s t : Term n) :
    Proof Δ (.eq (width k (Target.body d g m t)) (width k (Target.body d g m s))) :=
  (Permanent.widthEq _ _).eqTrans ((mapTwo .add (.refl _)
    (mapOne Lists.size ((pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq))).eqTrans
      (Permanent.widthEq _ _).symmEq)

def projectControls (t : Term n) (hx : Proof Δ (inBoard k (Target.body d g m s) x)) :
    Proof Δ (.eq (project k x (Target.body d g m t)) (project k x (Target.body d g m s))) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    have ds : Proof (Internal.lower x (.numeral k) :: Δ)
        (.eq (fst (Target.body d g m t)) (fst (Target.body d g m s))) :=
      (pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq
    have later := (Return.readEq (Target.body d g m t) le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans hit))
    exact (Projection.hasDot later).eqTrans (Projection.hasDot hit).symmEq
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (Projection.noDot (ordinaryNone _ lt)).eqTrans (Projection.noDot (ordinaryNone _ lt)).symmEq

def sameDots (k : Nat) (p d g m s t : Term n) :
    Ledger.Stay.Prefix (snapshot k p (Target.body d g m s)) (snapshot k p (Target.body d g m t)) := by
  intro Γ x a h
  have ds := Prefix.Check.dotsEq (Δ := Γ) (archive k p) k (Target.body d g m s)
  have dt := Prefix.Check.dotsEq (Δ := Γ) (archive k p) k (Target.body d g m t)
  have hx := replaceBound (Projection.countOf ds) (.refl _) (Grid.inside h)
  have hy := replaceBound (sameWidth k d g m s t).symmEq (.refl _) hx
  have eq := (Projection.pointOf dt hy).eqTrans ((projectControls t hx).eqTrans
    ((Projection.pointOf ds hx).symmEq.eqTrans (Inputs.value h)))
  exact (Inputs.available (replaceBound (Projection.countOf dt).symmEq (.refl _) hy)).eqTrans (mapOne .succ eq)

def sameEdge (t : Term n)
    (h : Proof Δ (Travel.Birth.boundedEdge (snapshot k p (Target.body d g m s)) x y)) :
    Proof Δ (Travel.Birth.boundedEdge (snapshot k p (Target.body d g m t)) x y) := by
  have data := unpackEdge h
  have len := sameWidth (Δ := Δ) k d g m s t
  exact projectEdge p (replaceBound len.symmEq (.refl _) (.conjLeft data))
    (replaceBound len.symmEq (.refl _) (.conjLeft (.conjRight data)))
    (changeMem (mapOne .rightCode ((leftField (pairFields.right _ _)).eqTrans
      (leftField (pairFields.right _ _)).symmEq)) (.conjRight (.conjRight data)))

def changeControls (t : Term n) (old : Proof Δ (board k labels (Target.body d g m s))) :
    Proof Δ (board k labels (Target.body d g m t)) := by
  refine build ?_
  intro A y live
  let dest := snapshot k .zero (Target.body d g m t)
  let B := Ledger.tagged labels dest y (Ledger.row (height labels dest y))
  have hit : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have rel := Ledger.Stay.rel (sameDots k .zero d g m t s) live
  have pos := Ledger.Stay.bound (sameDots k .zero d g m t s) live
  have src := obtainRow (PRA.under B (PRA.under A old)) (PRA.under B pos)
    (Ledger.moveTag (PRA.under B rel) hit)
  exact .impIntro (transport (fun h => h) (sameDots k .zero d g m s t) (fun h => sameEdge t h) src)

def controlsState (t : Term n) (old : Proof Δ (state k labels p (Target.body d g m s))) :
    Proof Δ (state k labels p (Target.body d g m t)) := by
  have rest := Proof.conjRight old
  have tail := Proof.conjRight rest
  have both := Proof.conjRight tail
  exact .conjIntro (Identity.replaceControls t (.conjLeft old)) (.conjIntro (.conjLeft rest)
    (.conjIntro (.conjLeft tail) (.conjIntro (changeControls t (.conjLeft both)) (.conjRight both))))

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
