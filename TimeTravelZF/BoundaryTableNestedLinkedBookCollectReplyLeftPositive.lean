import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftPayload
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

variable {bound : Term n}

def relocate (pages : Proof Δ (.eq P p)) (eq : Proof Δ (.eq B b))
    (ok : Proof Δ (.conj (certified k N table p b log labels w f x c)
      (MobilePair.Tree.ok k labels tape bound (snapshot k p b) c))) :
    Proof Δ (.conj (certified k N table P B log labels w f x c)
      (MobilePair.Tree.ok k labels tape bound (snapshot k P B) c)) := by
  have v := Paste.viewEq (Δ := Δ) k pages eq
  have src := Proof.conjLeft ok
  have chk := Proof.conjRight src
  have hd₀ := Proof.conjLeft chk
  have edge := (mapTwo (paramCourse Ledger.Physical.step) (.refl c) v).eqTrans (Proof.conjLeft hd₀)
  have slot := (mapTwo (paramCourse TreeCheck.step) (.refl c)
    (mapTwo .pairCode (.refl labels) v)).eqTrans (Proof.conjRight hd₀)
  have guard := (mapTwo (paramCourse (MobilePair.Tree.step k)) (.refl c)
    (mapTwo .pairCode (.refl (pair labels tape)) (mapTwo .pairCode (.refl bound) v))).eqTrans (Proof.conjRight ok)
  exact .conjIntro (.conjIntro (Nested.change pages eq (.conjLeft src))
    (.conjIntro (.conjIntro edge slot) (.conjRight chk))) guard


def restorePositive (b a d v j z : Term n)
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p u)))
    (cut : Proof Δ (Internal.lower (size tape) (.unary .succ bound)))
    (old : Proof Δ (.conj (certified k N table p u log labels w f x c)
      (MobilePair.Tree.ok k labels tape bound (snapshot k p u) c))) :
    let B := Merge.output k u b (Travel.fields a d v j z)
    Proof Δ (.conj (certified k N table p B log labels w f x c)
      (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p B) c)) := by
  let s := snapshot k p u
  let t := Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.returned k p u b a d v j z
  have pre : Ledger.Stay.Prefix (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,riseReturned]
    exact fun h => Saved.dotSlot _ _ h
  have move : Ledger.Seal.Geometry.Moves (rise s) (rise t) := by
    unfold s t
    rw [Preserve.riseSnapshot,riseReturned]
    exact leftGeometry _ _ _ _ _ _ _ _ _
  exact Bank.transport pre move (fun h => h) (fun h => h) (withinPrev cut) sync old
    (Nested.restore b a d v j z (.conjLeft (.conjLeft old)))

def positiveAt (k : Nat) (N table log labels tape x : Term n) (z : Term n) (dst : Row n) :=
  Formula.conj (certified k N table dst.log dst.board log labels (positiveEnv x) (matrixAt z)
    (positiveValue x) (positiveTree x))
    (MobilePair.Tree.ok k labels tape (size tape) (snapshot k dst.log dst.board) (positiveTree x))

def positive
    (pages : Proof Δ (.eq dst.log src.log))
    (board : Proof Δ (.eq dst.board (destination k src z x).board))
    (len : Proof Δ (.eq (size labels) (size src.log)))
    (pos : Proof Δ (Inputs.inRange src.log .zero))
    (ids : Proof Δ (Identity.state k src.log src.board))
    (old : Proof Δ (priorProof k N table log labels tape z x src)) :
    Proof Δ (positiveAt k N table log labels tape x z dst) := by
  have info := Proof.conjRight old
  have saved := Identity.page (Proof.conjRight ids) (Proof.conjLeft info)
  have sync := syncSaved len pos saved
  exact relocate pages board (restorePositive _ _ _ _ _ _ sync (.conjLeft old) (.conjRight info))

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
