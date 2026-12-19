import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRenewStep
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)
def modeThree (routes : Proof Δ (Safe.routes N s labels t r))
    (test : Proof Δ (.eq (Service.mode t) (.numeral 3))) :
    Proof Δ (Safe.insertion false N s labels t r) := by
  refine Service.dispatch routes ?_ ?_ (fun _ => .logical (.premise .zero)) ?_ ?_
  · intro h
    exact .absurd (.impElim (Anchor.distinct 3 1 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 3 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 3 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 3 5 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))

def checked (pass : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (SourceBudget.input k a))) :
    let src := Batch.Mixed.now k policy (SourceBudget.input k a) i
    Proof Δ (Color.Checked.state (snapshot k src.log src.board)) := by
  let src := Batch.Mixed.now k policy (SourceBudget.input k a) i
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have pos := Clocked.reached pass
  have pages : Proof Δ (.eq (fst (snapshot k src.log src.board)) (archive k src.log)) := pairFields.left _ _
  exact .conjIntro (.conjIntro
    (Projection.board pages pos (pairFields.right _ _) (.conjLeft state))
    (Projection.archived pages pos (.conjRight state))) (MixedDiagonal.reached pass)

def openAt
    (bank : Proof Δ (Bank.valid k labels tape N p table log))
    (match₀ : Proof Δ (Seal.Match.valid labels tape N))
    (board : Proof Δ (Color.Checked.state (snapshot k p b)))
    (safe : Proof Δ (Safe.insertion false N (snapshot k p b) labels (note z) (refAt (fst z))))
    (point : let v := Annotation.frame (note z)
      Proof Δ (Travel.slot (dots (snapshot k p b)) (rep v) (Support.point N (rep v) (Exit.key v) .zero)))
    (tree : Proof Δ (certified k N table p b log labels (ProofTree.Context.resume (note z)) (source z) x c))
    (guard : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b) c)) :
    let v := Annotation.frame (note z)
    Proof Δ (Bank.result k N p table b log labels tape (size tape) (Exit.key v) (bodyOf v) (argsOf v)
      (ProofTree.Context.resume (note z)) x c) := by
  let t := note z
  let v := Annotation.frame t
  have info := Proof.conjRight safe
  have src := Proof.conjRight (Proof.conjRight info)
  have fact := Proof.conjLeft src
  have sc := Support.Check.Scope.extract (Proof.conjRight (Proof.conjRight src))
  have frame := ProofTree.Context.branchEnv (Δ := Δ) (Annotation.counter t) v
  have obj := (Proof.conjLeft frame).eqTrans (PairRange.nonempty (Proof.conjLeft sc)).symmEq
  have pt := (Env.readMap obj .zero).eqTrans (Env.first _ _)
  have eq := mapTwo .pairCode (.refl (Exit.key v)) (mapTwo .pairCode (.refl N) (mapOne Lists.indices pt))
  have tag := mapTwo .pairCode (Proof.refl (Δ := Δ) Term.zero) eq
  have read := ((mapTwo Lists.lookup (.refl _) pt).eqTrans point).eqTrans (mapOne .succ tag.symmEq)
  exact Bank.reopen (.conjIntro bank (.conjIntro match₀ (.conjIntro board
    (.conjIntro read (.conjIntro (.conjRight (.conjRight fact))
      (.conjIntro (SetReply.relabel (.conjLeft fact) tree) guard))))))

end Left
end MobilePair
end Ticket
end SetReply
end Replay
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
