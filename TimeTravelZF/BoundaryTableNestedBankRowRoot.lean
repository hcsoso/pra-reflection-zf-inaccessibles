import TimeTravelZF.BoundaryTableNestedBankRowSteps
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

def absent (L t j : Term n) := (Travel.slot L t (Ledger.row j)).neg

def extendOne (old : Proof Δ (absent L t j))
    (last : Proof Δ (.imp (.eq x (Ledger.row j)) .falsum)) :
    Proof Δ (absent (Travel.snoc L x) t j) := by
  let A := Travel.slot (Travel.snoc L x) t (Ledger.row j)
  have hit : Proof (A :: Δ) A := assumeEq
  refine .impIntro (casesOf (Internal.compare t (size L)) ?_ ?_)
  · let B := Internal.lower t (size L)
    have le := Sequence.Coverage.leLast (Grid.inside hit)
    have e := PairRange.antisymm (PRA.under B le) assumeEq
    have same := (mapTwo Lists.lookup (.refl (Travel.snoc L x)) e.symmEq).eqTrans (Travel.Birth.last _ _)
    exact (.impElim (PRA.under B (PRA.under A last))
      ((Inputs.value same).symmEq.eqTrans (Inputs.value (PRA.under B hit))))
  · let B := upper t (size L)
    have before := Inputs.available (g := L) (i := t) (Δ := B :: A :: Δ) (PairRange.strictBound assumeEq)
    have same := (Inputs.value (Travel.Birth.keep x before)).symmEq.eqTrans (Inputs.value (PRA.under B hit))
    exact .impElim (PRA.under B (PRA.under A old)) (before.eqTrans (mapOne .succ same))

def addPage (old : Proof Δ (absent L t j))
    (last : Proof Δ (.imp (.eq x (Ledger.row j)) .falsum)) :
    Proof Δ (absent (savedPage L x) t j) :=
  .impIntro (.impElim (PRA.under _ (extendOne old last)) (replaceSlot (extendEq _ _) assumeEq))


def noZero : Proof Δ (Formula.eq .zero (Ledger.row j)).neg :=
  .impIntro (.impElim (nodeLive _ _) (Proof.symmEq assumeEq))

def noBank : Proof Δ (Formula.eq Ledger.bank (Ledger.row j)).neg :=
  .impIntro (.impElim (ProofTree.inactive (i := 2) (j := 3) (by decide))
    ((Ledger.headEqOf assumeEq).eqTrans (headEq _ _)))

def startEmpty (t j : Term n) : Proof Δ (absent .zero t j) :=
  .impIntro (.impElim noZero ((Env.empty _).symmEq.eqTrans (Inputs.value assumeEq)))

def seedAbsent (t j : Term n) : Proof Δ (absent seedTags t j) := by
  have base : Proof Δ (absent BankSeed.labels t j) :=
    addPage (addPage (addPage (startEmpty t j) noZero) noZero) noBank
  exact addPage (addPage (addPage (addPage base noZero) noZero) noZero) noZero

def seedBoard (k : Nat) (b : Term n) : Proof Δ (board k seedTags b) := by
  refine build ?_
  intro A y _
  let s := snapshot k .zero b
  let B := Ledger.tagged seedTags s y (Ledger.row (height seedTags s y))
  have h : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  exact .impIntro (.absurd (.impElim (seedAbsent _ _) (.conjRight h)))

def seedPages (k : Nat) (p : Term n) : Proof Δ (pages k seedTags p) :=
  Entries.build (.impIntro ((verify _ _ _).give (seedBoard _ _)))

def atTime (k : Nat) (init : Program 1) (emit decide : Program 3) (g i : Term n) :=
  let L := tape k init emit decide g i
  Formula.conj (Travel.slot L two Ledger.bank)
    (atBoard k L (Batch.Mixed.now k (strategy k init emit decide) g i))

def beginAt (k : Nat) (init : Program 1) (emit decide : Program 3) (a : Term n) :
    Proof Δ (atTime k init emit decide (SourceBudget.input k a) .zero) := by
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  have pass := Inputs.empty (Δ := Δ) (Batch.Mixed.check k pol) g
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have len := Proof.conjLeft (alignedAtStart (Δ := Δ) k pol a)
  have pos := Proof.conjRight (Proof.conjRight (Span.beginAt (Δ := Δ) k pol a))
  exact .conjIntro (firstTag _ _ _ _ _) (changeLabels (initialTags _ _ _ _ _)
    (.conjIntro id (.conjIntro (extendBound pos (incBound (fitOfGap (zeroAdd _))))
      (.conjIntro len.symmEq (.conjIntro (seedBoard _ _) (seedPages _ _))))))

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
