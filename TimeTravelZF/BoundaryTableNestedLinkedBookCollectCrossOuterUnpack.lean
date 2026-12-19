import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRules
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
def attach (env : Proof Δ (equalEnv w y))
    (tree : Proof Δ (Parametric.valid ρ N p s log y f x c)) :
    Proof Δ (Parametric.Checked.usable ρ N p s log w f x c) := by
  have eq := (Parametric.ownerEq tree).symmEq
  have fields := mapOne bindings eq
  exact .conjIntro (Parametric.relabel eq (.refl _) (.refl _) tree)
    (.conjIntro ((Proof.conjLeft env).eqTrans (mapOne .leftCode fields))
      ((Proof.conjRight env).eqTrans (mapOne .rightCode fields)))

def openRows (old : Proof Δ (Parametric.Checked.checks ρ N p s log w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    Proof Δ (Parametric.Checked.checks ρ N p s log w (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
      (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs)) := by
  have ticket := Parametric.Checked.take (Proof.conjRight (Proof.conjRight (Inputs.select old hit)))
  have env := Proof.conjRight ticket
  have child := Proof.conjRight (Parametric.split (Proof.conjLeft ticket))
  exact Inputs.extend (Inputs.extend old (Parametric.Checked.give (attach env (.conjRight child))))
    (Parametric.Checked.give (attach env (.conjLeft child)))

def opened (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    Proof Δ (Vault.checked k labels tape s w (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
      (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs)) := by
  have left := Proof.conjLeft (Proof.conjRight old)
  have ticket := Parametric.Checked.take (Proof.conjRight (Proof.conjRight (Inputs.select left hit)))
  have data := MobilePair.Tree.read (Proof.conjLeft ticket) (Vault.select (.conjLeft old) hit)
  have kids := Proof.impElim (Proof.conjLeft (Proof.conjRight data)) (headEq _ _)
  exact .conjIntro (Vault.add (Vault.add (.conjLeft old) (.conjRight kids)) (.conjLeft kids))
    (.conjIntro (openRows left hit) (openRows (.conjRight (.conjRight old)) hit))

def unpackGuards (old : Proof Δ (Branch.guards k policy a i table log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 9 d))) :
    Proof Δ (Branch.guards k policy a i table log labels tape w shelf
      (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
      (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs)) := by
  have p0 := Proof.conjRight old
  have p1 := Proof.conjRight p0
  have p2 := Proof.conjRight p1
  have p3 := Proof.conjRight p2
  have p4 := Proof.conjRight p3
  have p5 := Proof.conjRight p4
  have p6 := Proof.conjRight p5
  exact .conjIntro (.conjLeft old) (
    .conjIntro (.conjLeft p0) (
    .conjIntro (.conjLeft p1) (
    .conjIntro (.conjLeft p2) (
    .conjIntro (.conjLeft p3) (
    .conjIntro (.conjLeft p4) (
    .conjIntro (.conjLeft p5) (opened p6 hit)))))))

def unpaired (i tape pc x log labels w shelf ctx xs cs : Term n) :=
  let d := TreeScan.argument x
  Branch.pack (.unary .succ i) (padLabels tape 2)
    (Replay.pack pc (lhs x) log (padLabels labels 2) w shelf
      (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))
      (Schedule.splitRows ctx d xs) (Schedule.splitRows ctx d cs))

def unpack
    (old : Proof Δ (Replay.active k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt fallback))
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (Unary.emitAt rest)
      (Shared.update k (Unary.decideAt fallback))) a i table log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (TreeScan.enabled unpackRule scanner x ctx)) :
    let t := unpaired i tape pc x log labels w shelf ctx xs cs
    Proof Δ (Branch.state k init (Unary.emitAt rest) (Shared.update k (Unary.decideAt fallback))
      scanner a (fst t) table (fst (snd t)) (snd (snd t))) := by
  have ready := Replay.recover old
  have shape := Proof.conjLeft (unpackElim ok)
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight (unpackElim ok)))
  have child := Unary.unpack (.conjLeft ready) ok
  have pulse := Unary.play (Proof.conjLeft ready) (Thin.unpackCmd _ _ _ _ _ _ shape)
  have guard := unpackGuards (carry old (.conjLeft pulse) safe) hit
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have out := Replay.enter child (ArithmeticReturn.split rows (.conjRight ready) hit)
  have top := Proof.refl (Δ := Δ) (unpaired i tape pc x log labels w shelf ctx xs cs)
  exact Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write (rightField (rightField top)) out guard)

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
