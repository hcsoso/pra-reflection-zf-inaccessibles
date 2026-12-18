import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegistration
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

namespace Cutting

def value (k : Nat) (N pc l w xs : Term n) (mid : Row n) :=
  let b := debit mid.board
  Travel.denial (Series.handle k N mid.log b .zero 0) (Series.handle k N mid.log b .zero 1)
    (dest l pc w) xs

def ptr (k : Nat) (N pc F l log w xs ctx : Term n) (mid : Row n) :=
  let b := debit mid.board
  let x := Series.handle k N mid.log b .zero 0
  let z := Series.handle k N mid.log b .zero 1
  let t := memo k N pc l w xs mid
  record (packet t (reference log F ctx .zero .zero) (Env.obj w))
    (Series.body k N mid.log b .zero 1) .zero
    (time k N mid.log b .zero 0) (time k N mid.log b .zero 1) N
    (.unary Lists.indices x) (.unary Lists.indices z)

def cert (k : Nat) (N pc F l log w xs ctx : Term n) (mid : Row n) :=
  TreeScan.node (Cert.header (Exit.neg F) (value k N pc l w xs mid) w
    (ptr k N pc F l log w xs ctx mid)) .zero .zero

def guards (labels s w F x z : Term n) : Proof Δ (Head.guards labels s
    (TreeScan.node (Cert.header (Exit.neg F) x w z) .zero .zero)) := by
  refine .conjIntro (Ledger.Physical.make w z ?_) (TreeCheck.make w z ?_)
  · exact .conjIntro (Ledger.Physical.other (by decide) (by decide) (by decide))
      (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))
  · exact .conjIntro (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))
      (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))

variable {mid : Row n}

def savedCost (k : Nat) (N : Term n) (mid : Row n)
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel mid.board))) :
    Proof Δ (SourceBudget.spent mid.board (Series.body k N mid.log (debit mid.board) .zero 1)) := by
  let b := mid.board
  have paid := batchPaid (Δ := Δ) k N mid.log (fst b) (parts b) (companions b) (charge b) (pointer b) .zero 1
  exact .conjIntro ((Proof.impElim (zeroCases _) fuel).eqTrans
    (mapOne .succ (leftField paid).symmEq)) (rightField paid)

def newborn (log xs : Term n)
    (site : Proof Δ (Placement.part table pc (cutCell F ctx l R)))
    (fit : Proof Δ (ObjectWalk.DiagonalRead.accepts (size (Env.obj w)) F))
    (credit : Proof Δ (Internal.lower N (.unary .succ (required F))))
    (env : Proof Δ (Env.live (width k (debit mid.board)) (Env.obj w)))
    (pages : Proof Δ (.eq dst.log (Series.logAt k N mid.log (debit mid.board) .zero 2)))
    (board : Proof Δ (.eq dst.board (Series.body k N mid.log (debit mid.board) .zero 2)))
    (saved : Proof Δ (SourceBudget.funds N (Series.body k N mid.log (debit mid.board) .zero 1) l))
    (active : Proof Δ (SourceBudget.funds N dst.board R)) :
    let next := extended k N pc F l log w xs ctx mid
    Proof Δ (archived k N table dst.log dst.board next (size next) w (Exit.neg F)
      (value k N pc l w xs mid) (cert k N pc F l log w xs ctx mid)) := by
  let b := debit mid.board
  let u := Series.body k N mid.log b .zero 1
  let p := Series.logAt k N mid.log b .zero 1
  have fresh := ChoiceBatch.register k N mid.log b .zero 0 pages board
  have link := ChoiceBatch.unpack fresh
  have diag := afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) (archive k dst.log) board
  have stored := Birth.storePair site fresh (withinPrev credit) saved active
  have issued := OrdinaryCall.issuePair log w xs ctx .zero .zero fresh stored diag env
  have data := ByTable.ordinary issued
  have eq := sourceEq (Δ := Δ) log F ctx .zero .zero
  have pay := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode eq.symmEq))) credit
  exact Nested.leaf (ByTable.atBirth data fit) (.conjIntro (Fresh.referenceBound _ _ _ _ _ _)
    (.conjIntro (Saved.nextTime _ _ _ _ _ 0)
      (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ link) (.conjIntro (freePin _ (.conjLeft (.conjLeft saved))) pay))))

end Cutting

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
