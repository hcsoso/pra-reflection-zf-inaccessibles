import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetPacket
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
open Path.Retain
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

open Support.Check.Origin (colHole collectionKey)
def collectHead
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    let g := SourceBudget.input k a
    let dst := Batch.Mixed.now k (Block.policyAt k init rest decide) g (Ordinary.bump 4 i)
    let q := Term.binary (Collection.direct k) g (Block.exitCode k init rest decide g i)
    Proof Δ (both k (snapshot k dst.log dst.board) (Nested.Right.moved k (Shelf.saved (Collection.ticket x ctx cs)) w)
      (Collection.target x) (fst (snd (snd q))) (snd (snd (snd q)))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let v := Shelf.saved (Collection.ticket x ctx cs)
  let r := Ordinary.bump 2 (width k src.board)
  let h := Ordinary.bump 2 (size src.log)
  let j := firstArg x
  let c := matrixAt x
  have hit := Collection.activate pre en
  have trace := Proof.conjLeft (Proof.conjRight (Collection.run pre en))
  have info := Proof.impElim (Proof.impElim (Collection.checked a i table pc x log labels w shelf ctx xs cs next) pre) en
  have fit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft info))
  have child := Selected.rebind (Proof.conjRight hit) (Selected.closed trace)
    (Selected.objects k v w r h (pair j c) 5) (TriggerDraw.collectionIndependent _ j fit)
  let mid := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  have born := issue (collectionTicket k (header g).budget pc w r (pair j c) h mid (Cross.atIssue pre en)) child
  have lft := TagReturn.packObject (k := Left.ReserveCheck.packetGuard) .zero .zero (.conjLeft hit) (.conjLeft born)
  have rgt := TagReturn.packObject (k := Check.packetGuard k) .zero .zero (.conjLeft hit) (.conjRight born)
  let z := Collection.ticket x ctx cs
  let reg := fun m => Batch.Mixed.reg k pol g (Ordinary.bump m i)
  have packet := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Collection.run pre en)))
  have eq := (mapTwo (Collection.direct k) (Proof.refl g) packet).eqTrans
    (Collection.directEq k g (reg 0) (reg 1) (reg 2) (Shelf.saved z) (trip (header g).budget z)
      log pc w (matrixAt x) (firstArg x) .zero (reg 4) (reg 3) (CollectRequest.anchorAt g (pt w (firstArg x)))
      (Block.sendLink z) .zero (pair z shelf))
  have payload := rightField (rightField eq)
  exact rename (collectionKey j c).symmEq (leftField payload).symmEq (rightField payload)
    (.conjIntro lft rgt)


def collectGuards
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape
      w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let L := padLabels labels 7
    let H := padLabels tape 7
    let z := Collection.ticket x ctx cs
    let pool := snoc shelf .zero
    let q := Term.binary (Collection.direct k) g (Block.exitCode k init rest decide g i)
    Proof Δ (Branch.guards k pol a (Ordinary.bump 4 i) table (logAt k init rest decide a i pc x log w)
      L H (ProofTree.Context.resume (note z)) pool (TreeScan.push (source z) (savedCtx z))
      (TreeScan.push (fst (snd (snd q))) (savedXs z))
      (TreeScan.push (returnTree k z w (Collection.target x) q) (savedTrees pool z))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have trace := Proof.conjLeft (Proof.conjRight (Collection.run pre en))
  have neg := Collection.evidence pre en
  have ret := Proof.conjRight (Proof.conjRight trace)
  have history := recoverHistory pre en
  have caller := Proof.conjRight (Proof.conjRight (Proof.conjRight history))
  have hit := Proof.conjLeft caller
  have store := Proof.conjLeft (Proof.conjRight caller)
  have land := Selected.arrive (policy := pol) (g := g) (i := Ordinary.bump 3 i)
    (.conjRight neg) (.conjLeft neg) ret hit store
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have keys := Proof.impElim (Proof.impElim (Collection.checked a i table pc x log labels w shelf ctx xs cs next) pre) en
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjLeft keys))
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have head := collectHead pre en
  exact finish (q := .binary (Collection.direct k) g (Block.exitCode k init rest decide g i))
    (collectFunds pre safe en) (collectTail pre (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight safe))))))) en) (.conjLeft land)
    (Mobile.collectClear x) same (.conjLeft head) (.conjRight head)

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
