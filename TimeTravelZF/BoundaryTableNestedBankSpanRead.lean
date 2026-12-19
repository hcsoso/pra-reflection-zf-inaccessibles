import TimeTravelZF.BoundaryTableNestedBankSpanCopy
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
open Prefix.Check (view)
open Travel.Birth (boundedEdge)

def raw (k : Nat) (b y : Term n) := Env.get (fst b) (.binary .sub y (.numeral k))
def creditAt (d : Term n) := fst (snd (snd (snd d)))
def historyAt (d : Term n) := snd (snd (snd (snd d)))

def roofRecord (h : Triple Δ k b x W y) :
    Proof Δ (Numerals.ceiling k b x W (snd (snd (raw k b W)))) := by
  let d := raw k b W
  have hit := actualSlot h.hw h.wBound
  have name := (Identity.raw hit).symmEq.eqTrans h.roof
  have id := (pairFields.left _ _).symmEq.eqTrans (leftField name)
  have both := (predSucc _).symmEq.eqTrans ((mapOne .pred id).eqTrans (predSucc _))
  have i := (pairFields.left _ _).symmEq.eqTrans (leftField both)
  have f := (pairFields.right _ _).symmEq.eqTrans (rightField both)
  have d₀ := (PairRange.allPairs (Δ := Δ) d).symmEq.eqTrans
    (mapTwo .pairCode i ((PairRange.allPairs _).symmEq.eqTrans (mapTwo .pairCode f (.refl _))))
  exact .conjIntro h.hw (.conjIntro (hit.eqTrans (mapOne .succ d₀)) h.left)

def bankRecord (old : Proof Δ (marked k b y)) :
    let d := raw k b y
    Proof Δ (Return.ordinary k b y (dot (fst d) .zero two (creditAt d) (historyAt d))) := by
  let d := raw k b y
  have hy := Proof.conjLeft old
  have hit := actualSlot hy (ordinaryPoint old)
  have r := (Prefix.Check.read .zero hy).eqTrans (Projection.hasDot hit)
  have f := (mapOne .leftCode r).symmEq.eqTrans (.conjLeft (.conjRight old))
  have t := (mapOne .leftCode (mapOne .rightCode r)).symmEq.eqTrans (.conjRight (.conjRight old))
  exact hit.eqTrans (mapOne .succ ((Identity.splitDot d).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode f (mapTwo .pairCode t (.refl _))))))

def bankLink (h : Triple Δ k b x W y) (old : Proof Δ (marked k b y))
    (al : Proof Δ (BankSeed.aligned L p)) :
    let d := raw k b y
    Proof Δ (Prefix.link k p b L W y (dot (fst d) .zero two (creditAt d) (historyAt d))
      two Ledger.bank (Env.get p two)) :=
  .conjIntro h.hw (.conjIntro h.hy (.conjIntro h.right (.conjIntro (bankRecord old)
    (.conjIntro (.conjRight al) (Inputs.available
      (replaceBound (Proof.conjLeft al).symmEq (.refl _) (Grid.inside (.conjRight al))))))))

def owner (x W y : Term n) :
    Proof Δ (.eq (Bank.owner (Multi.row x W y)) y) := by
  have t := tailEq (Δ := Δ) (.numeral 1) (Multi.triple x W y)
  have u := (Ledger.tailEqOf t).eqTrans (tailEq _ _)
  have v := (Ledger.tailEqOf u).eqTrans (tailEq _ _)
  exact (Ledger.headEqOf v).eqTrans (headEq _ _)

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
