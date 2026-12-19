import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRenewRight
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

namespace Bank
variable {next more limit : Term n}

def transport (pre : Ledger.Stay.Prefix (rise (snapshot k p b)) (rise (snapshot k P B)))
    (move : Ledger.Seal.Geometry.Moves (rise (snapshot k p b)) (rise (snapshot k P B)))
    (E : Ledger.Extends (rise labels) (rise next)) (T : Ledger.Extends (rise tape) (rise more))
    (lt : Proof Δ (Internal.lower limit bound))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (h : Proof Δ (.conj (certified k N table p b log labels w f x c)
      (MobilePair.Tree.ok k labels tape bound (snapshot k p b) c)))
    (new : Proof Δ (archived k N table P B log (size log) w f x c)) :
    Proof Δ (.conj (certified k N table P B log next w f x c)
      (MobilePair.Tree.ok k next more limit (snapshot k P B) c)) := by
  have old := Proof.conjLeft (Proof.conjLeft h)
  have checks := Proof.conjRight (Proof.conjLeft h)
  have head := Proof.conjLeft checks
  have lift : Ledger.PacketPhysicalRows.Raised (snapshot k p b) (snapshot k P B) :=
    fun hit => Ledger.Physical.liftEntry move.same move.edge hit
  exact .conjIntro (.conjIntro new
    (.conjIntro (.conjIntro (Ledger.PacketPhysicalRows.preserve lift old (.conjLeft head))
      (Ledger.PacketStay.preserve pre E old sync (.conjRight head))) (.conjRight checks)))
    (MobilePair.Keep.preserve pre E ⟨fun hit => move.same hit⟩ T old
      (.conjIntro sync (.conjIntro lt (.conjRight h))) (.conjRight head))

def draw (d i a e l z : Term n)
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (h : Proof Δ (.conj (certified k N table p b log labels w f x c)
      (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b) c))) :
    let P := savedPage p b
    let B := afterBirth k N p b d (tag i a e)
    Proof Δ (.conj (certified k N table P B log (snoc labels l) w f x c)
      (MobilePair.Tree.ok k (snoc labels l) (snoc tape z) (size (snoc tape z)) (snapshot k P B) c)) := by
  refine transport ?_ ?_ (extendOne labels l) (extendOne tape z)
    (withinPrev (replaceBound (Travel.Birth.length tape z).symmEq (.refl _) (withinSelf _)))
    sync h (Nested.draw d i a e (.conjLeft (.conjLeft h)))
  · change Ledger.Stay.Prefix _ (rise (Preserve.current k N p b d i a e))
    rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact fun hit => Preserve.dotSlot _ _ _ _ _ hit
  · change Ledger.Seal.Geometry.Moves _ (rise (Preserve.current k N p b d i a e))
    rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact ⟨fun hit => (Preserve.directed _ _ _ _ _ _ _ _).edge hit, fun hit => birthEdge _ _ _ _ _ hit⟩

def first (d e : Term n) (h : Proof Δ (rightData k labels tape N p b table log key F xs w x c)) :
    Proof Δ (rightData k (snoc labels .zero) (snoc tape .zero) N (savedPage p b)
      (afterBirth k N p b d (tag .zero .one e)) table log key F xs w x c) := by
  have len := Proof.conjLeft h
  have size₀ := Proof.conjLeft (Proof.conjRight h)
  have pos := Proof.conjRight (Proof.conjRight h)
  have boards := Proof.conjLeft (Proof.conjRight pos)
  have old := Proof.conjRight (Proof.conjRight pos)
  have atKey := Proof.conjRight (Proof.conjRight old)
  have env := Proof.conjRight (Proof.conjRight atKey)
  have nums := Proof.conjRight (Proof.conjRight env)
  have sync := syncSaved len (Proof.conjLeft pos) (Proof.conjLeft boards)
  have bank := blank b .zero len (Proof.conjLeft pos) (Proof.conjRight boards)
    (Proof.conjLeft old) (Proof.conjLeft (Proof.conjRight old))
  refine .conjIntro ((Travel.Birth.length _ _).eqTrans ((mapOne .succ len).eqTrans (Target.appendSize p b).symmEq))
    (.conjIntro ((Travel.Birth.length _ _).eqTrans ((mapOne .succ size₀).eqTrans (Target.appendSize p b).symmEq))
      (.conjIntro (Clocked.appended _ _) (.conjIntro (Identity.append _ _ _ _ _ boards)
        (.conjIntro (.conjLeft bank) (.conjIntro (.conjRight bank) ?_)))))
  exact .conjIntro (Preserve.dotSlot _ _ _ _ _ (.conjLeft atKey))
    (.conjIntro (Travel.Birth.keep _ (.conjLeft (.conjRight atKey))) (.conjIntro (.conjLeft env)
      (.conjIntro (.conjLeft (.conjRight env)) (.conjIntro (.conjLeft nums)
        (draw d .zero .one e .zero .zero sync (.conjRight nums))))))

end Bank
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
