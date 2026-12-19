import TimeTravelZF.BoundaryTableNestedLabelRun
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

def alignedAtStart (k : Nat) (policy : Program 3) (a : Term n) :
    Proof Δ (BankSeed.aligned seedTags (Batch.Mixed.now k policy (SourceBudget.input k a) .zero).log) := by
  have eq := (Batch.Mixed.startEq (Δ := Δ) k policy (SourceBudget.input k a)).eqTrans (seedEq _ _ _)
  exact BankSeed.rewrite (leftField (leftField (leftField eq))) (alignStage _ _ _ 4)

def physicalAtStart (k : Nat) (policy : Program 3) (a : Term n) :
    BankSeed.Facts Δ k (amount (.unary (SourceBudget.fuel k) a))
      (Batch.Mixed.now k policy (SourceBudget.input k a) .zero).board := by
  have eq := (Batch.Mixed.startEq (Δ := Δ) k policy (SourceBudget.input k a)).eqTrans (seedEq _ _ _)
  exact (stageFacts _ _ _ 4).change (rightField (leftField (leftField eq)))

def initialTags (k : Nat) (init : Program 1) (emit decide : Program 3) (a : Term n) :
    Proof Δ (.eq (tape k init emit decide (SourceBudget.input k a) .zero) seedTags) :=
  (startTape _ _ _ _ _).eqTrans (seeded (.conjLeft (alignedAtStart _ _ _)))

def replaceSlot (eq : Proof Δ (.eq L p)) (ok : Proof Δ (Travel.slot p t x)) :
    Proof Δ (Travel.slot L t x) :=
  (mapTwo Lists.lookup eq (.refl _)).eqTrans ok

def firstTag (k : Nat) (init : Program 1) (emit decide : Program 3) (a : Term n) :
    Proof Δ (Travel.slot (tape k init emit decide (SourceBudget.input k a) .zero) two Ledger.bank) :=
  replaceSlot (initialTags _ _ _ _ _) (.conjRight (alignedAtStart k (strategy k init emit decide) a))

def supplyAtStart (k : Nat) (init : Program 1) (emit decide : Program 3) (a : Term n) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k (strategy k init emit decide) g .zero
    Proof Δ (Ledger.Facts.supply (tape k init emit decide g .zero) (snapshot k src.log src.board)
      (.numeral (k+2))) := by
  have data := physicalAtStart (Δ := Δ) k (strategy k init emit decide) a
  exact .conjIntro (Prefix.Check.live _ data.hi)
    (Prefix.Check.tagged _ data.hi data.insert (firstTag _ _ _ _ _))

def seedInPRA (k : Nat) (init : Program 1) (emit decide : Program 3) :
    let g := SourceBudget.input k (.var 0 : Term 1)
    let src := Batch.Mixed.now k (strategy k init emit decide) g .zero
    Proof (n := 0) [] (.all (Ledger.Facts.supply (tape k init emit decide g .zero)
      (snapshot k src.log src.board) (.numeral (k+2)))) :=
  .allIntro (supplyAtStart _ _ _ _ _)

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
