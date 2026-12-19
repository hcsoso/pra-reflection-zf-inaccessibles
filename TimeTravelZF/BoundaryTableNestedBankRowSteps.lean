import TimeTravelZF.BoundaryTableNestedBankRowPlain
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
def simple (labels v R z : Term n) :=
  Term.ternary .ifZero (fst z) (Labels.extend labels (decode v).log (decode R).log)
    (Prefix.tags labels (snd (snd z)))

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z))
    (al : Proof Δ (BankSeed.aligned labels (decode v).log))
    (old : Proof Δ (atBoard k labels (decode v))) :
    Proof Δ (atBoard k (simple labels v R z) (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact changeLabels (selectZero _ _ choice)
      (standard (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice)))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    have paid := Proof.impElim (.conjRight (PRA.under B ok)) choice
    exact changeLabels (selectLive _ _ choice)
      (matched (src := Batch.write k (Generate.config a) (decode v) (fst (snd z)) (snd (snd z))) (decodeEq eq)
        (.impElim (rowAll _ _ _ _ _ _ _) (.conjIntro (Batch.chargedLive (.conjRight paid))
          (.conjIntro (PRA.under B al) (debitState (PRA.under B old))))))

def updated (labels v R z y : Term n) :=
  Term.ternary .ifZero (fst z) (simple labels v R (snd z))
    (.ternary .ifZero (.unary .pred (fst z))
      (padLabels (Travel.snoc labels (safeLabel y)) 2)
      (Labels.blanks labels (.unary .succ (.unary .succ (snd z)))))

def advanceWord (y : Term n) (out : Proof Δ (.eq R (Batch.Mixed.update k a v z)))
    (ok : Proof Δ (Batch.Mixed.guard k a v z))
    (al : Proof Δ (BankSeed.aligned labels (decode v).log))
    (old : Proof Δ (atBoard k labels (decode v))) :
    Proof Δ (atBoard k (updated labels v R z y) (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact changeLabels (selectZero _ _ choice) (batchStep eq (.impElim (.conjLeft (PRA.under A ok)) choice)
      (PRA.under A al) (PRA.under A old))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans (selectLive _ _ choice)
    let C := Formula.eq (.unary .pred (fst z)) .zero
    refine changeLabels (selectLive _ _ choice) (Orient.split C ?_ ?_)
    · have h : Proof (C :: B :: Δ) C := assumeEq
      have step := (PRA.under C eq).eqTrans (selectZero _ _ h)
      exact changeLabels (selectZero _ _ h)
        (matched (src := Insertion.issue k (Generate.config a) (decode v) (snd z))
          (decodeEq step) (issued _ _ y (PRA.under C (PRA.under B old))))
    · have h : Proof (C.neg :: B :: Δ) C.neg := .logical (.premise .zero)
      have step := (PRA.under C.neg eq).eqTrans (selectLive _ _ h)
      exact changeLabels (selectLive _ _ h)
        (matched (src := Batch.Roofs.write k (Generate.config a) (decode v) (.unary .succ (snd z)))
          (decodeEq step) (.impElim (roofAll _ _ _ _ _ _) (debitState (PRA.under C.neg (PRA.under B old)))))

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
