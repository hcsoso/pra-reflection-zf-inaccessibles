import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterJoin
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Invoke
open Path.Retain
open MobilePair.Bind (sealAt)

def restoreMobile (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (old : Proof Δ (Vault.aligned k labels tape (snapshot k p b) ctx xs cs))
    (inside : Proof Δ (Inputs.inRange (Env.obj w) j))
    (hit : Proof Δ (mem ctx z)) (e : Proof Δ (.eq z (Inst.result f j))) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b)
      (Thin.Instance.cert w ctx xs cs z f j)) := by
  let s := snapshot k p b
  have tree := Join.align rows hit
  have ok := mobile rows old hit
  have dir := RebuildRows.startRestore inside e
  have moved := Guarded.preserve (key := pair (pair labels tape) (size tape)) (sealProof k _) dir tree
    ((sealAt k labels tape (size tape) s _).eqTrans ok)
  have child := (sealAt k labels tape (size tape) s _).symmEq.eqTrans moved
  exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 10) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ child)) (ProofTree.inactive (by decide)))))

def restoreCheck (givenAt : Proof Δ (Thin.Instance.given k N table p b log bound w ctx xs cs x))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs)) :
    let f := fst (TreeScan.argument x)
    let j := snd (TreeScan.argument x)
    let z := Exit.premise (lhs x)
    Proof Δ (Vault.checked k labels tape (snapshot k p b) w (Thin.Instance.context ctx f)
      (TreeScan.push (Thin.Instance.value w ctx xs z j) xs) (Thin.Instance.trees x w ctx xs cs)) := by
  have data := Proof.conjRight givenAt
  have rest₁ := Proof.conjRight data
  have src := Proof.conjRight rest₁
  have info := Cert.Vault.instFacts (Proof.conjRight src)
  have slots := WidthScan.instanceAtPart (WidthScan.change (Proof.conjLeft info) (.refl _) (Proof.conjLeft src))
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have prem := Proof.conjRight (Proof.conjRight info)
  have hit := Proof.conjLeft prem
  have eq := Proof.conjRight prem
  have self := Depth.Color.Checked.read (Proof.conjLeft rest₁)
    (Prefix.Check.live _ (Env.objectBound (Proof.conjLeft data) (snd (TreeScan.argument x))))
  have guards := Proof.conjRight old
  exact Vault.includeHead old (restoreMobile (.conjLeft givenAt) (.conjLeft old) inside hit eq)
    (TagReturn.packObject (k := Left.ReserveCheck.packetGuard) .zero .zero self
      (TagBinding.restoreValid (k := Left.ReserveCheck.packetGuard) inside eq
        (align Left.ReserveCheck.packetGuard (.conjLeft guards) hit)))
    (TagReturn.packObject (k := Check.packetGuard k) .zero .zero self
      (TagBinding.restoreValid (k := Check.packetGuard k) inside eq
        (align (Check.packetGuard k) (.conjRight guards) hit)))

def instStart (i tape pc x log labels w shelf ctx xs cs : Term n) :=
  let d := TreeScan.argument x
  let z := Exit.premise (lhs x)
  Left.Register.pack i log labels tape w shelf (Thin.Instance.context ctx (fst d))
    (TreeScan.push (Thin.Instance.value w ctx xs z (snd d)) xs) (Thin.Instance.trees x w ctx xs cs)
    (tagTerm 10 (fst d)) (Decode.branch pc x w ctx xs cs log shelf)

def inst
    (old : Proof Δ (Replay.active k init (Service.emitAt k (Call.requestAt k other rest))
      (Service.update k (Call.responseAt k alternate fallback)) Replace.scanner a i table pc x log labels w shelf ctx xs cs))
    (extra : Proof Δ (Branch.guards k (Left.policyAt k init other rest alternate fallback)
      a i table log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled Inst.rule Replace.scanner x ctx)) :
    Proof Δ (Vault.state k init other rest alternate fallback Replace.scanner a table
      (instStart i tape pc x log labels w shelf ctx xs cs)) := by
  have both := Replay.recover old
  have pre := Proof.conjLeft both
  have deep := Proof.conjRight both
  have r := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight r))
  have chk := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have diag := MixedDiagonal.reached (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft r)))
  have site := Proof.conjLeft (Proof.conjRight r)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have h := Proof.conjIntro rows (Proof.conjIntro (Proof.conjLeft data)
    (Proof.conjIntro diag (Proof.conjIntro (Proof.conjLeft (Proof.conjRight data)) en)))
  have result := Proof.impElim (Proof.impElim (Proof.impElim
    (Synthesis.instanceProof _ table _ _ log (size log) w ctx xs cs labels x) h) chk) (Proof.conjRight deep)
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight extra))))))
  exact launch old extra (.conjIntro (.conjLeft result) (.conjIntro (.conjLeft deep) (.conjRight result)))
    (restoreCheck h checked) (Thin.Instance.command pc w xs cs log shelf en)
end Invoke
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
