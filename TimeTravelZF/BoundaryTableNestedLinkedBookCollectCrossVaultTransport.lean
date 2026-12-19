import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossVaultAppend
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

open Path.Retain
def carry (G : TagReturn.Guard) (D : Track.Batch.Directed (rise s) (rise t))
    (eq : Proof Δ (ProofTree.Context.equalEnv w y))
    (old : Proof Δ (Answer.PreserveRows.rows G s y ctx xs cs)) :
    Proof Δ (Answer.PreserveRows.rows G t w ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact Parametric.Checked.give (.conjIntro (Check.Cells.carry (G := G) D (.conjLeft (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))) (.conjIntro
    ((Proof.conjLeft (PRA.under _ eq)).eqTrans (.conjLeft (.conjRight (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))))
    ((Proof.conjRight (PRA.under _ eq)).eqTrans (.conjRight (.conjRight (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))))))

def moveRows (D : Ledger.Stay.Prefix (rise s) (rise t))
    (E : Ledger.Extends (rise labels) (rise L))
    (B : Track.Batch.Directed (rise s) (rise t))
    (T : Ledger.Extends (rise tape) (rise H))
    (le : Proof Δ (Internal.lower (size H) (size tape)))
    (eq : Proof Δ (ProofTree.Context.equalEnv w y))
    (old : Proof Δ (Parametric.Checked.checks ρ N p s log y ctx xs cs))
    (sync : Proof Δ (Ledger.Stay.synced labels s))
    (guard : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
    (cells : Proof Δ (checked k labels tape s y ctx xs cs)) :
    Proof Δ (checked k L H t w ctx xs cs) :=
  .conjIntro (preserve D E B T le old sync guard (.conjLeft cells))
    (.conjIntro (carry Left.ReserveCheck.packetGuard B eq (.conjLeft (.conjRight cells)))
      (carry (Check.packetGuard k) B eq (.conjRight (.conjRight cells))))

def thaw (b a d v j z : Term n)
    (eq : Proof Δ (ProofTree.Context.equalEnv y w))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p u)))
    (old : Proof Δ (Shelf.valid k N table p u log bound w ctx xs cs))
    (ok : Proof Δ (Tail.checks labels (snapshot k p u) ctx xs cs))
    (cells : Proof Δ (checked k labels tape (snapshot k p u) w ctx xs cs)) :
    Proof Δ (checked k labels tape (snapshot k p (Merge.output k u b (Travel.fields a d v j z))) y ctx xs cs) := by
  let s := snapshot k p u
  let t := Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.returned k p u b a d v j z
  have pre : Ledger.Stay.Prefix (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,riseReturned]
    exact fun h => Saved.dotSlot _ _ h
  have move : Track.Batch.Directed (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,riseReturned]
    exact Saved.directed _ _ _ _ _ _ _ _ _
  exact moveRows pre (fun h => h) move (fun h => h) (withinSelf _) eq old sync (.conjRight ok) cells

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
