import TimeTravelZF.CertificateSessionCounterLast
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnBoth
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
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


open Path.Retain
open Answer.PreserveRows (denialAtAny place)
open Aux.Replay (sourceGrade)

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt
open Arithmetic.Certificate.Parameter
namespace PositiveRows
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option pp.maxSteps 120

def law (k : Nat) (σ : Fin 13 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let log := σ 4
  let labels := σ 5
  let tape := σ 6
  let w := σ 7
  let x := σ 8
  let c := σ 9
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  Formula.imp (secure k g v) (.imp (secure k g s)
    (.imp (geometryAt k v) (.imp (geometryAt k s)
    (.imp (Inputs.inRange src.log .zero) (.imp (Inputs.inRange dst.log .zero)
    (.imp (.eq (size labels) (size src.log))
    (.imp (.eq src.board (Merge.output k (σ 10) (σ 11) (σ 12)))
    (.imp (.eq dst.log (savedPage src.log (debit src.board)))
    (.imp (.eq dst.board (joined k N src.log src.board w))
    (.imp (reserve k N src.board w)
    (.imp (projected k N table src.log src.board log labels tape w x c)
    (.imp (Internal.lower (Merge.cap (travelData k N src.log src.board w)) (required negative))
      (both k N table src.log src.board log labels tape w x c dst.log dst.board)))))))))))))

def derive {v₀ v₁ : Term n}
    (start : Proof Δ (secure k g v₀)) (finish : Proof Δ (secure k g v₁))
    (first : Proof Δ (geometryAt k v₀)) (last : Proof Δ (geometryAt k v₁))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v₀).log .zero))
    (pos' : Proof Δ (Inputs.inRange (Generate.decode v₁).log .zero))
    (len : Proof Δ (.eq (size labels) (size (Generate.decode v₀).log)))
    (land : Proof Δ (.eq (Generate.decode v₀).board (Merge.output k u b q)))
    (pages : Proof Δ (.eq (Generate.decode v₁).log
      (savedPage (Generate.decode v₀).log (debit (Generate.decode v₀).board))))
    (board : Proof Δ (.eq (Generate.decode v₁).board
      (joined k (header g).budget (Generate.decode v₀).log (Generate.decode v₀).board w)))
    (old : Proof Δ (reserve k (header g).budget (Generate.decode v₀).board w))
    (data : Proof Δ (projected k (header g).budget table (Generate.decode v₀).log
      (Generate.decode v₀).board log labels tape w x c))
    (funds : Proof Δ (Internal.lower (Merge.cap (travelData k (header g).budget
      (Generate.decode v₀).log (Generate.decode v₀).board w)) (required negative))) :
    Proof Δ (both k (header g).budget table (Generate.decode v₀).log (Generate.decode v₀).board
      log labels tape w x c (Generate.decode v₁).log (Generate.decode v₁).board) := by
  let src := Generate.decode v₀
  let dst := Generate.decode v₁
  have ids := Proof.conjRight finish
  have eq : Proof Δ (.eq (fst (snapshot k dst.log dst.board)) (Supply.archive k dst.log)) :=
    pairFields.left _ _
  have diag : Proof Δ (Color.Checked.state (snapshot k dst.log dst.board)) :=
    .conjIntro (.conjIntro (Projection.board eq pos' (pairFields.right _ _) (.conjLeft ids))
      (Projection.archived eq pos' (.conjRight ids))) (.conjLeft (.conjRight last))
  have sync := syncSaved len pos (Proof.conjLeft (Proof.conjRight start))
  have closed := Restore.closedAt (Paste.viewEq k (.refl src.log) land)
    (Proof.conjLeft (Paste.physical k (Supply.archive k src.log) u b q))
  have order := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft first))))
  have info := Proof.conjRight (Proof.conjLeft data)
  have edge := Proof.conjLeft (Proof.conjRight (Proof.conjRight info))
  have hit := witnessBelow dst.log board old order edge
  exact combine funds pages board (.conjLeft (.conjLeft ids)) diag sync closed old hit data

def proof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (law k σ) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (?_)))))))))))))
  exact derive (k := k) (g := σ 0) (v₀ := σ 1) (v₁ := σ 2) (table := σ 3)
    (log := σ 4) (labels := σ 5) (tape := σ 6) (w := σ 7) (x := σ 8) (c := σ 9)
    (u := σ 10) (b := σ 11) (q := σ 12)
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ ((.succ (.zero))))))))))))
    (.logical (.premise (.succ ((.succ ((.succ ((.succ (.zero))))))))))
    (.logical (.premise (.succ ((.succ ((.succ (.zero))))))))
    (.logical (.premise (.succ ((.succ (.zero))))))
    (.logical (.premise (.succ (.zero))))
    (.logical (.premise .zero))
end PositiveRows

end CounterReturn
end Collect
end Permit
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
