import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRetain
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

namespace Service
namespace Least
namespace Drawing
open Reindex

def paddedAt (labels j : Term n) := Labels.blanks labels (.unary .succ (.unary .succ j))

def commandAt (k : Nat) (init : Program 1) (emit decide : Program 3) (a i j : Term n) :=
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  Formula.conj (.eq (Batch.Mixed.action k pol g i) (Batch.Mixed.requestRoofs j))
    (nonzeroTerm (Frame.fuel (Batch.Mixed.now k pol g i).board))

def prepared (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i table labels log shelf : Term n) :=
  let src := Batch.Mixed.now k (strategy k init emit decide) (SourceBudget.input k a) i
  Formula.conj (Records.ready k init emit decide scanner a i table log shelf labels)
    (Book.holds k labels src.log log shelf)

def effect (k : Nat) (policy : Program 3) (g i j : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let ref := Batch.Roofs.write k (header g) src (.unary .succ j)
  Formula.conj (matchesRow dst ref) (SourceBudget.spent src.board dst.board)

def done (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i j table labels log shelf : Term n) :=
  Formula.conj (effect k (strategy k init emit decide) (SourceBudget.input k a) i j)
    (prepared k init emit decide scanner a (.unary .succ i) table (paddedAt labels j) log shelf)

def execute
    (old : Proof Δ (prepared k init emit decide scanner a i table labels log shelf))
    (cmd : Proof Δ (commandAt k init emit decide a i j)) :
    Proof Δ (done k init emit decide scanner a i j table labels log shelf) := by
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let N := (header g).budget
  have ready := Proof.conjLeft old
  have clock := Proof.conjLeft ready
  have passed := Proof.conjLeft clock
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached passed))
  have run := Batch.Mixed.roofsStep passed (Proof.conjLeft cmd) (Proof.conjRight cmd)
  have matchRow := Proof.conjRight run
  have pages := Proof.conjLeft matchRow
  have board := Proof.conjLeft (Proof.conjRight matchRow)
  have cost := Batch.Roofs.spent (src := src) (header g) k (.unary .succ j) (Proof.conjRight cmd)
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  have paid : Proof Δ (SourceBudget.spent src.board dst.board) :=
    .conjIntro ((Proof.conjLeft cost).eqTrans (mapOne .succ (mapOne .leftCode ctl).symmEq))
      ((mapOne .rightCode ctl).eqTrans (Proof.conjRight cost))
  have flags := Proof.conjRight clock
  have rows := Proof.conjRight flags
  have records := Proof.conjRight ready
  have start : Proof Δ (retained k N table src.log (debit src.board) labels log shelf) :=
    .conjIntro (.conjLeft rows) (.conjIntro (Safe.relocate _ (.refl _) (.conjRight rows))
      (.conjIntro (.conjRight records) (.conjRight old)))
  have mid := Proof.impElim (.impElim
    (uniform k N table src.log (debit src.board) labels log shelf (.unary .succ j))
    (Prefix.Check.debitState id)) start
  have endRows := move pages (.refl _) dst.board mid
  have data := Proof.conjRight endRows
  have both := Proof.conjRight data
  have tapeEq := Labels.advanceRoofs (Proof.conjLeft flags) (Proof.conjLeft cmd)
  exact .conjIntro (.conjIntro matchRow paid) (.conjIntro
    (.conjIntro (.conjIntro (.conjLeft run) (.conjIntro tapeEq
      (.conjIntro (.conjLeft endRows) (.conjLeft data))))
      (.conjIntro (.conjLeft records) (.conjLeft both))) (.conjRight both))

def executeLaw (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i j table labels log shelf : Term n) :=
  Formula.imp (prepared k init emit decide scanner a i table labels log shelf)
    (.imp (commandAt k init emit decide a i j)
      (done k init emit decide scanner a i j table labels log shelf))

def executeInPRA (k : Nat) (init : Program 1) (emit decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (executeLaw k init emit decide scanner (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (execute (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Drawing
end Least
end Service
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
