import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossCredit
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
namespace Answer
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

def mobile (k : Nat) (N table p b log labels tape w f x c : Term n) :=
  Formula.conj (certified k N table p b log labels w f x c)
    (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b) c)

def stay (B a d v j z : Term n)
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (old : Proof Δ (mobile k N table p b log labels tape w f x c)) :
    Proof Δ (mobile k N table (savedPage p (debit b))
      (Merge.output k (debit b) B (Travel.fields a d v j z)) log
      (snoc labels .zero) (snoc tape .zero) w f x c) := by
  let s := snapshot k p b
  let mid := snapshot k p (debit b)
  let archived₀ := snapshot k (savedPage p (debit b)) (debit b)
  let dst := Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.returned k (savedPage p (debit b)) (debit b) B a d v j z
  have charge : Ledger.Stay.Prefix (rise s) (rise mid) := by
    change Ledger.Stay.Prefix _ (rise (Preserve.paid k p b))
    unfold s
    rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact fun hit => Preserve.debitDot hit
  have paid : Seal.Geometry.Moves (rise s) (rise mid) := by
    change Seal.Geometry.Moves _ (rise (Preserve.paid k p b))
    unfold s
    rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact ⟨fun hit => (Preserve.debitDirected _ _ _).edge hit,fun hit => chargeEdge hit⟩
  have pages : Ledger.Stay.Prefix (rise mid) (rise archived₀) := by
    unfold mid archived₀
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact fun h => (mapTwo Lists.lookup (Saved.sameDots _ _ _ _) (.refl _)).eqTrans h
  have same : Seal.Geometry.Moves (rise mid) (rise archived₀) := by
    unfold mid archived₀
    rw [Preserve.riseSnapshot,Preserve.riseSnapshot]
    exact Seal.Geometry.Moves.board ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)
  have pre : Ledger.Stay.Prefix (rise archived₀) (rise dst) := by
    unfold archived₀ dst
    rw [Preserve.riseSnapshot,riseReturned]
    exact fun h => Saved.dotSlot _ _ h
  have move : Seal.Geometry.Moves (rise archived₀) (rise dst) := by
    unfold archived₀ dst
    rw [Preserve.riseSnapshot,riseReturned]
    exact leftGeometry _ _ _ _ _ _ _ _ _
  have all : Seal.Geometry.Moves (rise s) (rise dst) :=
    ⟨fun hit => move.same (same.same (paid.same hit)),fun hit => move.edge (same.edge (paid.edge hit))⟩
  have archivedTree := Nested.appendPage (debit b) (Nested.pay (Proof.conjLeft (Proof.conjLeft old)))
  exact MobilePair.Bank.transport (fun h => pre (pages (charge h))) all
    (Ticket.extendOne labels .zero) (Ticket.extendOne tape .zero)
    (withinPrev (replaceBound (Travel.Birth.length tape .zero).symmEq (.refl _) (withinSelf _)))
    sync old (Nested.restore B a d v j z archivedTree)

def stayLaw (k : Nat) (N table p b log labels tape w f x c B a d v j z : Term n) :=
  Formula.imp (Ledger.Stay.synced labels (snapshot k p b))
    (.imp (mobile k N table p b log labels tape w f x c)
      (mobile k N table (savedPage p (debit b))
        (Merge.output k (debit b) B (Travel.fields a d v j z)) log
        (snoc labels .zero) (snoc tape .zero) w f x c))

def stayInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (stayLaw k (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact stay _ _ _ _ _ _ (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Answer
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
