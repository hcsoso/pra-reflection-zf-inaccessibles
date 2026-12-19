import TimeTravelZF.BoundaryTableNestedBankSpanArchive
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

def openingBoard (k : Nat) (N : Term n) :
    Proof Δ (board k (Permanent.opening k N)) := by
  refine build ?_
  intro A₁ A₂ y hit
  have le := replaceBound (Permanent.openingWidth _ _) (.refl _) (Proof.conjLeft hit)
  have both := PairRange.antisymm (withinPrev le) (ordinaryPoint hit)
  exact .absurd (.impElim (diffLive le) ((mapTwo .sub both (.refl _)).eqTrans (diffSelf _)))

def seedState (k : Nat) (N : Term n) :
    Proof Δ (state k (BankSeed.log k N) (BankSeed.board k N)) := by
  have start := openingBoard (Δ := Δ) k N
  have first : Proof Δ (board k (Permanent.first k N .zero)) :=
    roofStep _ _ _ _ _ start
  have second : Proof Δ (board k (BankSeed.before k N)) :=
    roofStep _ _ _ _ _ first
  have all := save (save (save (Entries.nil _ _) start) first) second
  have past := Grid.inside (Prefix.bankPage (Δ := Δ) k N)
  refine .conjIntro (append second ?_) (.conjIntro all past)
  intro A₁ A₂ A₃ _ _
  exact (seed (BankSeed.initial k N)).recover (secondWidth k N .zero)

def rootState (k : Nat) (c a : Term n) :
    Proof Δ (state k (header (Launch.root k c a)).archive (header (Launch.root k c a)).base) := by
  have F := Launch.readRoot (Δ := Δ) k c a
  exact replace F.log F.baseEq
    (controlsState _ (replace (.refl _) (Frame.unpack _).symmEq (seedState k (Launch.amount c))))

def beginAt (k : Nat) (policy : Program 3) (a : Term n) :
    let src := Batch.Mixed.now k policy (SourceBudget.input k a) .zero
    Proof Δ (state k src.log src.board) := by
  have e := (Batch.Mixed.startEq (Δ := Δ) k policy (SourceBudget.input k a)).eqTrans (seedEq _ _ _)
  exact replace (leftField (leftField (leftField e))) (rightField (leftField (leftField e)))
    (seriesState _ _ 4 (rootState k _ a))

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
