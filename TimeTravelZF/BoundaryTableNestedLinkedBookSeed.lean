import TimeTravelZF.BoundaryTableNestedLinkedBookStart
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

def opening (k : Nat) (rest decide scanner : Program 3) (a : Term n) :=
  let pol := Block.policyAt k (initCode k) rest decide
  let labels := Labels.initial k pol (SourceBudget.input k a)
  live k (initCode k) rest decide scanner a .zero (sourceTable k a) .zero (SourceBudget.tree k a)
    .zero labels Reindex.emptyFrame .zero .zero .zero .zero
    (.unary Schedule.selectCode (Seed.rootBranch k a .zero .zero .zero))

def openEmpty (rest decide : Program 3)
    (proof : Proof Δ (TreeScan.provesAt scanner (SourceBudget.tree k a) .zero))
    (sizeOk : Proof Δ (WidthScan.valid (SourceBudget.tree k a) .zero)) :
    Proof Δ (opening k rest decide scanner a) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k (initCode k) rest decide
  have recs : Proof Δ (Records.ready k (initCode k) (Block.tickets k rest) (Block.updatesAt decide)
      scanner a .zero (sourceTable k a) .zero .zero (Labels.initial k pol g)) :=
    .conjIntro (.conjIntro (Inputs.empty _ _) (.conjIntro (Labels.startTape _ _ _ _ _)
      (.conjIntro (Labels.initializeSize _) (Safe.nil _ _ _ _ _))))
      (.conjIntro (SourceLog.initial _ _ _) (Store.initial _ _ _ _))
  exact .conjIntro (.conjIntro recs (.conjIntro (initialSite pol proof sizeOk)
    (.conjIntro (Shelf.empty _ _ _ _ _ _ _ _) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (empty _ _ _) (.conjIntro (.conjIntro (Ledger.Physical.empty _) (TreeCheck.empty _ _))
      (initialQueue _ _ _ _)))

def zf (rest decide : Program 3) (ok : Proof Δ (.eq (.unary (Theory.refute 0) a) .one)) :
    Proof Δ (opening 0 rest decide Replace.scanner a) := by
  have checked := Theory.Compile.refutationValid 0 ok
  exact openEmpty rest decide (.conjLeft checked) (.conjRight checked)

def zfInPRA (rest decide : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute 0) (.var 0)) .one)
      (opening 0 rest decide Replace.scanner (.var 0)))) :=
  .allIntro (.impIntro (zf rest decide assumeEq))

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
