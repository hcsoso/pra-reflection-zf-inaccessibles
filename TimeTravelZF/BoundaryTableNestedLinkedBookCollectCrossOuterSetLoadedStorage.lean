import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedFiles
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

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Journal

def enter (j : Nat) (pol : Program 3) (a tape log shelf : Term n) :=
  let g := SourceBudget.input (j+1) a
  let src := Batch.Mixed.now (j+1) pol g .zero
  filed (j+1) (rules j) a (header g).budget (sourceTable (j+1) a)
    src.log (Labels.initial (j+1) pol g) tape log shelf

def enterOne (j i : Nat) (r : Request) (pol : Program 3) (a tape log shelf : Term n)
    (prev : Proof Δ (enter j pol a tape log shelf)) :
    Proof Δ (enter j pol a tape (put j i r (SourceBudget.input (j+1) a) log) (snoc shelf .zero)) := by
  have data := anchors (Δ := Δ) (j+1) pol a
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact add r.large _ _ (slotFrame j i) (ClosedUse.form r.body) link.past clock prev

def fileAll (j h : Nat) (pol : Program 3) (a tape : Term n) :
    Proof Δ (enter j pol a tape (book j (SourceBudget.input (j+1) a) h) (cells h)) := by
  induction h with
  | zero => exact nil _ _ _ _ _ _ _ _
  | succ h ih =>
    exact enterOne j h .collection pol a tape _ _ (enterOne j h .roofs pol a tape _ _ ih)

theorem readCells (g : Term n) (h : Nat) : read g (cells h) = cells h := by
  induction h with
  | zero => exact Term.subst_zero _
  | succ h ih =>
    unfold read at *
    simp only [cells,snoc,TreeScan.push,Term.subst_binary,Term.subst_zero,ih]

def savedAll (j : Nat) (pol : Program 3) (a tape : Term n) :
    let g := SourceBudget.input (j+1) a
    Proof Δ (enter j pol a tape (read g (plan j).log) (read g (plan j).shelf)) := by
  dsimp only
  rw [logEq]
  change Proof Δ (enter _ _ _ _ _ (read _ (cells (j+1))))
  rw [readCells]
  exact fileAll _ _ _ _ _

def blanks : Term n := padLabels (n := n) .zero 7

def paid (j : Nat) (pol : Program 3) (a : Term n) :
    let g := SourceBudget.input (j+1) a
    let src := Batch.Mixed.now (j+1) pol g .zero
    Proof Δ (funds (j+1) (Labels.initial (j+1) pol g) blanks (header g).budget src.log
      (sourceTable (j+1) a) (read g (plan j).log)) := by
  let g := SourceBudget.input (j+1) a
  let src := Batch.Mixed.now (j+1) pol g .zero
  let tags := Labels.initial (j+1) pol g
  have filedAll := savedAll (Δ := Δ) j pol a blanks
  have credit := Proof.conjRight (Proof.conjRight (Proof.conjRight filedAll))
  have bank : Proof Δ (MobilePair.Bank.valid (j+1) tags blanks (header g).budget src.log
      (sourceTable (j+1) a) (read g (plan j).log)) :=
    Start.blanks 7 (MobilePair.Bank.encode (MobilePair.Bank.blankRow _ _ _ _ _ _ _))
  have matched : Proof Δ (Seal.Match.valid tags blanks (header g).budget) :=
    Start.blanks 7 (Seal.Match.emptyRow _ _)
  exact .conjIntro credit (.conjIntro (.conjIntro (Start.tapeSize _ _ _) (.conjIntro bank matched))
    (Start.reserves (j+1) 7))

end Journal
end Loaded
end SetBirth
end Outer
end Vault
end Cross

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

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
