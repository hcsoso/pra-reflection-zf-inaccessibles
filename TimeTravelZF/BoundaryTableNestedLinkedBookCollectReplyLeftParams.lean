import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftTransfer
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

open Prefix.Check (paged)
variable {ar : Term n}

def canonical (hit : Proof Δ (Travel.slot (dots (paged ar k b)) j (Support.point N j key .zero))) :
    Proof Δ (.conj (inBoard k b j) (.eq (Return.history (physical k b j)) (Grid.indices j))) := by
  have row := inspect hit (payingIndex hit (pairFields.left _ _))
  have data := Proof.conjRight (Proof.conjRight row)
  exact .conjIntro (replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Grid.inside hit))
    ((Proof.conjRight (Proof.conjRight data)).eqTrans (Seal.Match.historyAt _ _ _))

def parameter (ar z : Term n)
    (left : Proof Δ (.conj (inBoard k u j) (.eq (Return.history (physical k u j)) (Grid.indices j))))
    (right : Proof Δ (.conj (inBoard k b y) (.eq (Return.history (physical k b y)) (Grid.indices y))))
    (small : Proof Δ (Internal.lower j (.unary .succ x)))
    (early : Proof Δ (Internal.lower y (.unary .succ x))) :
    let q := Travel.fields (physical k b y) d (physical k u j) j z
    Proof Δ (Travel.Agreement.agrees (Paste.state k ar u b q) x (Merge.image k u x)) := by
  have hx := extendBound (withinPrev (Proof.conjLeft left)) small
  have hy := extendBound (withinPrev (Proof.conjLeft right)) early
  have l := (mapTwo Lists.lookup (Proof.conjRight left) (.refl _)).eqTrans (rangeSlot small)
  have r := (mapTwo Lists.lookup (Proof.conjRight right) (.refl _)).eqTrans (rangeSlot early)
  exact OrdinaryCall.joinedAgreement ar hx hy (Merge.viaParameter d j z hx hy l r)

def parameters (ar d z : Term n)
    (left : Proof Δ (.conj (inBoard k u j) (.eq (Return.history (physical k u j)) (Grid.indices j))))
    (right : Proof Δ (.conj (inBoard k b y) (.eq (Return.history (physical k b y)) (Grid.indices y))))
    (small : Proof Δ (Env.live j xs))
    (early : Proof Δ (Env.live y xs)) :
    let q := Travel.fields (physical k b y) d (physical k u j) j z
    Proof Δ (Rows.done (Paste.state k ar u b q) xs xs (translated k u xs)) := by
  refine Inputs.build (.refl _) (View.mappedSize _ _ _) (.impIntro ?_)
  exact Inputs.change (.refl _) (.refl _)
    (Inputs.value (Merge.savedSlot k u (Inputs.available assumeEq))).symmEq
    (Rows.encode (parameter (d := d) ar z (PRA.under _ left) (PRA.under _ right)
      (Env.everyIndex (PRA.under _ small) _) (Env.everyIndex (PRA.under _ early) _)))

def parametersLaw (k : Nat) (ar N b u y j key d z xs : Term n) :=
  let q := Travel.fields (physical k b y) d (physical k u j) j z
  Formula.imp (Travel.slot (dots (paged ar k u)) j (Support.point N j key .zero))
    (.imp (Travel.slot (dots (paged ar k b)) y (Support.point N y key .zero))
      (.imp (Env.live j xs) (.imp (Env.live y xs)
        (Rows.done (Paste.state k ar u b q) xs xs (translated k u xs)))))

def parametersInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (parametersLaw k (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  iterate 4 apply Proof.impIntro
  exact parameters _ _ _ (canonical (.logical (.premise (.succ (.succ (.succ .zero))))))
    (canonical (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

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
