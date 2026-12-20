import TimeTravelZF.CertificateSessionCutGuardUpdate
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


namespace CutRight
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open Cutting
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff (rootSub)

def position (k : Nat) (c table pc x w : Term n) (src : Row n) :=
  Formula.conj (Placement.part table pc x)
    (.conj (Ordinary.entry src.board (Travel.Funding.depth x))
    (.conj (Internal.lower c (demand x))
    (.conj (Env.live (width k src.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w))) (Internal.lower src.grade .one)))))

def movement (k : Nat) (N : Term n) (src mid dst : Row n) :=
  Formula.conj (.eq mid.board (Series.body k N src.log (debit src.board) .zero 1))
    (.conj (.eq mid.grade src.grade)
    (.conj (SourceBudget.spent src.board mid.board)
    (.conj (.eq dst.log (Series.logAt k N mid.log (debit mid.board) .zero 2))
    (.conj (.eq dst.board (Series.body k N mid.log (debit mid.board) .zero 2))
    (.conj (.eq dst.grade mid.grade) (SourceBudget.spent mid.board dst.board))))))

def output (k : Nat) (c N table pc x log labels w ctx xs cs : Term n) (mid dst : Row n) :=
  let F := TreeScan.argument x
  let l := TreeScan.lhs x
  let next := Cutting.extended k N pc F l log w xs ctx mid
  let cert := Cutting.cert k N pc F l log w xs ctx mid
  let val := Cutting.value k N pc l w xs mid
  let G := TreeScan.push (Exit.neg F) ctx
  let X := TreeScan.push val xs
  let C := TreeScan.push cert cs
  Formula.conj (position k c table (.binary skipLeft pc l) (TreeScan.rhs x) w dst)
    (.conj (Shelf.valid k N table dst.log dst.board next (size next) w G X C)
      (Tail.checks labels (snapshot k dst.log dst.board) G X C))

def derive {mid : Row n} (shape : Proof Δ (.eq x (cutCell (TreeScan.argument x) ctx (TreeScan.lhs x) (TreeScan.rhs x))))
    (parent : Proof Δ (position k c table pc x w src))
    (moves : Proof Δ (movement k (header (Launch.root k c a)).budget src mid dst))
    (rows : Proof Δ (Shelf.valid k (header (Launch.root k c a)).budget table dst.log dst.board
      log (size log) w ctx xs cs))
    (chk : Proof Δ (Tail.checks labels (snapshot k dst.log dst.board) ctx xs cs)) :
    Proof Δ (output k c (header (Launch.root k c a)).budget table pc x log labels w ctx xs cs mid dst) := by
  let N := (header (Launch.root k c a)).budget
  let F := TreeScan.argument x
  let l := TreeScan.lhs x
  have site := Placement.place (Placement.expand (Proof.conjLeft parent) (mapOne tableCode shape))
  have prices := Proof.conjRight parent
  have entry := transferCost shape (Proof.conjLeft prices)
  have cost := replaceBound (.refl _) (SourceBudget.demandEq shape) (Proof.conjLeft (Proof.conjRight prices))
  have envs := Proof.conjRight (Proof.conjRight prices)
  have fit := WidthScan.cutParts (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight envs)))
  have covered := SourceBudget.cutBounds (.refl _) cost
  have spare : ∀ {y}, Proof Δ (Internal.lower c y) → Proof Δ (Internal.lower N (.unary .succ y)) :=
    fun h => replaceBound (readRoot k c a).budget.symmEq (.refl _) (withinNext (withinNext (incBound h)))
  have funds : Proof Δ (SourceBudget.funds N src.board (cutCell F ctx l (TreeScan.rhs x))) :=
    .conjIntro entry (extendBound (spare cost) (withinNext (withinSelf _)))
  have branches := Proof.conjRight (SourceBudget.cutBounds (.refl _) (Proof.conjRight funds))
  have first := Proof.conjRight moves
  have pair := Proof.conjRight (Proof.conjRight first)
  have second := Proof.conjRight pair
  have debit1 := Proof.conjLeft (Proof.conjRight first)
  have debit2 := Proof.conjRight (Proof.conjRight second)
  have room := SourceBudget.liveChild funds (Proof.conjLeft branches) debit1
  have saved := ChoiceBatch.child funds (Proof.conjLeft branches) debit1
    (savedCost k N mid (Ordinary.live (Proof.conjLeft room)))
  have liveRight := ChoiceBatch.child funds (Proof.conjRight branches) debit1 debit2
  let b := debit src.board
  have widthOne := (Frame.debitWidth (Δ := Δ) k mid.board).eqTrans
    ((mapOne (Machine.width k) (Proof.conjLeft moves)).eqTrans
      ((widthAfter k N src.log b .zero .zero .one (.binary (Machine.upperEdges k) b .zero)).eqTrans
        (mapOne .succ (Frame.debitWidth _ _))))
  have early := replaceBound widthOne.symmEq (.refl _) (withinNext (Proof.conjLeft envs))
  have born := newborn (mid := mid) (dst := dst) log xs site (Proof.conjLeft fit)
    (spare (Proof.conjLeft covered)) early (Proof.conjLeft pair) (Proof.conjLeft second) saved liveRight
  have widthEq := (mapOne (Machine.width k) (Proof.conjLeft second)).eqTrans
    ((Unary.widthPair k N mid.log mid.board).eqTrans
      (mapOne .succ (mapOne .succ (Frame.debitWidth k mid.board).symmEq)))
  have grade := (Proof.conjLeft (Proof.conjRight second)).eqTrans (Proof.conjLeft first)
  let t := Cutting.memo k N pc l w xs mid
  let target := Links.target t (reference log F ctx .zero .zero)
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log target).symmEq (.refl _)
    (withinNext (withinSelf _))
  have head := Cutting.guards (Δ := Δ) labels (snapshot k dst.log dst.board) w F
    (Cutting.value k N pc l w xs mid) (Cutting.ptr k N pc F l log w xs ctx mid)
  refine .conjIntro ?_ (.conjIntro (Shelf.insert (Shelf.increase le (Shelf.extendLog target rows)) born)
    (.conjIntro (Ledger.Physical.add (.conjLeft chk) (.conjLeft head))
      (TreeCheck.add (.conjRight chk) (.conjRight head))))
  exact .conjIntro (Placement.cut site).right (.conjIntro (.conjLeft liveRight)
    (.conjIntro (.conjRight (.conjRight (.conjRight covered)))
    (.conjIntro (replaceBound widthEq.symmEq (.refl _) (withinNext (withinNext early)))
    (.conjIntro (.conjRight (.conjRight fit)) (replaceBound grade.symmEq (.refl _)
      (.conjRight (.conjRight envs)))))))


end CutRight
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