import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedSlots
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
open Labels.BankTrace (physicalAtStart alignedAtStart)

def position (k : Nat) (pol : Program 3) (a : Term n) :=
  let src := Batch.Mixed.now k pol (SourceBudget.input k a) .zero
  snapshot k src.log src.board

def atStart (pol : Program 3) (a : Term n) {i₀ : Nat} (lt : i₀ < k) :
    Proof Δ (geometric k (Labels.initial k pol (SourceBudget.input k a)) (position k pol a) i₀) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g .zero
  let ar := Supply.archive k src.log
  have phys := physicalAtStart (Δ := Δ) k pol a
  have aligned := alignedAtStart (Δ := Δ) k pol a
  have tag := Labels.BankTrace.replaceSlot (Labels.seeded (.conjLeft aligned)) (.conjRight aligned)
  have bound : Proof Δ (slotBound k (.numeral i₀)) := Raise.numeralLe (i₀+1) k lt
  have live := Permanent.within src.board bound
  have diag := MixedDiagonal.beginAt (Δ := Δ) k pol g
  have hi := Prefix.Check.live ar phys.hi
  have here := Prefix.Check.live ar live
  exact .conjIntro (Depth.Color.Checked.read diag hi)
    (.conjIntro (.conjIntro hi (Prefix.Check.tagged ar phys.hi phys.insert tag))
    (.conjIntro (Depth.Color.Checked.read diag here)
    (.conjIntro (.conjIntro here (Prefix.Check.permanent ar src.board bound))
      (Prefix.Check.edge ar phys.hi live (phys.low bound)))))

def adjacentAtStart (pol : Program 3) (a : Term n) {i₀ : Nat} (lt : i₀+1 < k) :
    Proof Δ (boundedEdge (position k pol a) (.numeral i₀) (.numeral (i₀+1))) := by
  have phys := physicalAtStart (Δ := Δ) k pol a
  have lo : Proof Δ (slotBound k (.numeral i₀)) := Raise.numeralLe (i₀+1) k (by omega)
  have hi : Proof Δ (slotBound k (.numeral (i₀+1))) := Raise.numeralLe (i₀+2) k lt
  exact Prefix.Check.edge _ (Permanent.within _ lo) (Permanent.within _ hi)
    (phys.chain hi (withinSelf _))

def allLevels (j : Nat) (d : SourceData) (a tape : Term n) (r₀ : Nat → Responses n)
    (align : ∀ i ≤ j, (d.parts i).readAt (SourceBudget.input (j+1) a) =
      fill (j+1) i (older j Reindex.emptyFrame i) (r₀ i))
    (calls : let g := SourceBudget.input (j+1) a
             let pol := strategy (j+1) (image j d)
             let src := Batch.Mixed.now (j+1) pol g .zero
             ∀ i ≤ j, Proof Δ (callbacks (j+1) (header g).budget (sourceTable (j+1) a)
               src.log src.board (read g d.log) (Labels.initial (j+1) pol g) tape
               (extend (older j Reindex.emptyFrame i) i) (r₀ i))) :
    Proof Δ (levels j d a tape) :=
  geometryRoot align (fun _ h => atStart _ _ (Nat.lt_succ_of_le h))
    (fun _ h => adjacentAtStart _ _ (Nat.succ_lt_succ h)) calls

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
