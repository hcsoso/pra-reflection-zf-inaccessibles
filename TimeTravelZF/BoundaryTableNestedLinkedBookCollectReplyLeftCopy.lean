import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftGuard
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

namespace ReserveCheck

def move (hl : Proof Δ (.eq (Annotation.left t) (Annotation.left r)))
    (hf : Proof Δ (.eq (Annotation.frame t) (Annotation.frame r)))
    (hu : Proof Δ (.eq u v)) (old : Proof Δ (atRecord r v)) :
    Proof Δ (atRecord t u) := by
  have top := mapOne .leftCode hf
  have which := mapOne .leftCode (mapOne .pred top)
  have mode := mapThree .ifZero which top which
  have y := mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne bindings hf)))
  have marks := mapTwo Lists.member (marksEq hu) (mapTwo .pairCode y (mapOne .succ y))
  let P := Formula.eq (Annotation.left t) .zero
  let Q := Formula.eq (Service.mode t) (.numeral 3)
  have h := Proof.impElim (PRA.under P old) ((PRA.under P hl.symmEq).eqTrans assumeEq)
  exact .impIntro (.impIntro ((PRA.under Q (PRA.under P marks)).eqTrans
    (.impElim (PRA.under Q h) ((PRA.under Q (PRA.under P mode.symmEq)).eqTrans assumeEq))))

def pack (l A B c C D m : Term n) (old : Proof Δ (atRecord t u)) :
    let z := Nested.record (Track.Batch.packet t r m) u l A B c C D
    Proof Δ (atRecord (note z) (Shelf.saved z)) := by
  have e := Proof.refl (Δ := Δ) (Nested.record (Track.Batch.packet t r m) u l A B c C D)
  have et := Annotation.head (Annotation.head e)
  have eu := Annotation.head (Annotation.head (Annotation.tail e))
  have p := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode et)))
  have b := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode p)))
  exact move (mapOne .leftCode b) (mapOne .leftCode (mapOne .rightCode b)) eu old

def packet (k : Nat) (v q A B c C D : Term n) (old : Proof Δ (atRecord t u)) :
    Proof Δ (atRecord (Copy.packetNote k v q t A B c C D) u) := by
  have e := Proof.refl (Δ := Δ) (Copy.packetNote k v q t A B c C D)
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail e)))
  have b := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  exact move (Annotation.head b) (Annotation.head (Annotation.tail b)) (.refl _) old

def copy (k : Nat) (v q : Term n) (old : Proof Δ (rule f z)) :
    Proof Δ (rule f (Nested.Right.update k v q z)) := by
  apply Proof.impIntro
  exact pack _ _ _ _ _ _ _ (packet _ _ _ _ _ _ _ _ (.impElim (PRA.under _ old) assumeEq))

def copyLaw (k : Nat) (v q f z : Term n) :=
  Formula.imp (rule f z) (rule f (Nested.Right.update k v q z))

def copyInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (copyLaw k (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (copy _ _ _ (.logical (.premise .zero)))

end ReserveCheck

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
