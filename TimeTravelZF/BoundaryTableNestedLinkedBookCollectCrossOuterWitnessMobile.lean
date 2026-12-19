import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterBinding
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
open Path.Retain
open RebuildRows
open MobilePair.Bind (sealCheck regroup sealAt)
open Thin.Raise (tailTrees)
open Path.Retain.Rows (arg)

def entryLift {rev : Bool} {op : Program 2} (dir : Proof Δ (direction rev op t h v f y g))
    (old : Proof Δ (MobilePair.entry k labels tape bound s y g x)) :
    Proof Δ (MobilePair.entry k labels tape bound s v f x) := by
  let P := Formula.eq (hd f) .one
  have tag := (PRA.under P (Direction.tagAt dir)).eqTrans assumeEq
  have pts := Direction.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
  have dot := mapTwo getDefault (.refl (dots s)) (Proof.conjRight pts)
  refine .impIntro (Seal.mapAt (mapOne .leftCode dot)
    (mapTwo getDefault (.refl labels) (mapOne .leftCode (mapOne .rightCode dot)))
    (.impElim (PRA.under P old) tag) ?_)
  intro A B data
  exact MobilePair.change (PRA.under A (PRA.under B (.conjLeft pts)))
    (PRA.under A (PRA.under B (.conjRight pts))) (.refl _) data

def sealProof (k : Nat) (ρ : Program 2) : Guarded.Preserved ρ (sealCheck k) where
  read := by
    intro n Γ N p s log y g x c key tree chk
    have raw := Proof.conjRight (MobilePair.Tree.read tree ((regroup k key s c).eqTrans chk))
    have l := (regroup k (Δ := Γ) key s (lhs c)).symmEq
    have r := (regroup k (Δ := Γ) key s (rhs c)).symmEq
    refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · have h := Proof.impElim (PRA.under (.eq (hd g) (.numeral 9)) (.conjLeft raw)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft h)) ((PRA.under _ r).eqTrans (.conjRight h))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight raw))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight raw))) assumeEq)
  make := by
    intro n Γ rev op N p s log y g x c key t h₀ v f a b dir tree chk kids
    have h := Proof.conjLeft (MobilePair.Tree.read tree ((regroup k key s c).eqTrans chk))
    have l  := regroup k (Δ := Γ) key s a
    have r  := regroup k (Δ := Γ) key s b
    refine (regroup k _ _ _).symmEq.eqTrans (MobilePair.Tree.make _ _ (.conjIntro (entryLift dir h)
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
    · have both := Proof.impElim (PRA.under (.eq (hd f) (.numeral 9)) (.conjLeft kids)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft both)) ((PRA.under _ r).eqTrans (.conjRight both))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight kids))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight kids))) assumeEq)


def liftOne (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (Vault.aligned k labels tape (snapshot k p b) ctx xs cs))
    (live : Proof Δ (Inputs.inRange ctx j)) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b)
      (.binary Thin.Raise.program j (arg w a ctx xs cs))) := by
  let f := Env.get ctx j
  let x := Env.get xs j
  let c := Env.get cs j
  let s := snapshot k p b
  have tree := Proof.conjLeft (Parametric.Checked.take (Inputs.atRow rows live))
  have ok := (Vault.testEq k labels tape s f x c).symmEq.eqTrans (Inputs.atRow chk live)
  have dir := RebuildRows.startLift (Δ := Δ) f (owner c) a
  have eq := Thin.Raise.equation (Δ := Δ) j w a ctx xs cs
  have moved := Guarded.preserve (key := pair (pair labels tape) (size tape)) (sealProof k _) dir tree
    ((sealAt k labels tape (size tape) s c).eqTrans ok)
  exact (sealAt k labels tape (size tape) s _).symmEq.eqTrans
    (Path.Retain.Check.change (D := sealCheck k) eq moved)

def liftAll (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (Vault.aligned k labels tape (snapshot k p b) ctx xs cs)) :
    Proof Δ (Vault.aligned k labels tape (snapshot k p b) (imageOf Commute.targetLift ctx) xs
      (tailTrees w a ctx xs cs)) := by
  let h := imageOf Commute.targetLift ctx
  let t := tailTrees w a ctx xs cs
  have len := (Proof.conjLeft rows).eqTrans (Cert.Retype.length Commute.targetLift ctx).symmEq
  refine Inputs.build len (DynamicRows.length _ _ _) (.impIntro ?_)
  let j := Inputs.witness (Inputs.inspect (Vault.test k)) (size h)
    (Inputs.bundle (Vault.params labels tape (snapshot k p b)) h xs t)
  let P := Inputs.inRange h j
  have live := Cert.Retype.original (ctx := ctx) (i := j) (Δ := P :: Δ) assumeEq
  have moved := liftOne a (PRA.under P rows) (PRA.under P chk) live
  exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
    (DynamicRows.read Thin.Raise.program (arg w a ctx xs cs) live).symmEq
    ((Vault.testEq _ _ _ _ _ _ _).eqTrans moved)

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
