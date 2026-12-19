import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetClear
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Path.Retain
def both (k : Nat) (s w f x c : Term n) :=
  Formula.conj (Left.ReserveCheck.tree s w f x c) (Check.tree k s w f x c)

def rename (ef : Proof Δ (.eq f g)) (ex : Proof Δ (.eq x a)) (ec : Proof Δ (.eq d c))
    (old : Proof Δ (both k s w f x c)) :
    Proof Δ (both k s w g a d) :=
  .conjIntro (Parametric.changeCert ec (Parametric.relabel (.refl _) ef ex (.conjLeft old)))
    (Parametric.changeCert ec (Parametric.relabel (.refl _) ef ex (.conjRight old)))

def issue (hit : let t := specialNote k N src.log (debit src.board) pc w
             let u := Series.body k N src.log (debit src.board) .zero 1
             Proof Δ (.conj (Left.ReserveCheck.atRecord t u) (Check.atRecord k t u)))
    (old : let t := w
      Proof Δ (Parametric.valid ρ N p s log y (Exit.neg f) (Active.valAt k N v pc t src)
        (Active.retarget k N v q L f pc t y src))) :
    let t := w
    Proof Δ (both k s y (Exit.neg f) (Active.valAt k N v pc t src)
      (Active.retarget k N v q L f pc t y src)) := by
  let t := w
  let c := Active.certAt k N v q L f pc t src
  have e := Path.Retain.samePacket (Δ := Δ) .zero y (Exit.neg f) (Active.valAt k N v pc t src)
    c .zero (Nested.Right.moved k v t) (Exit.neg f)
  have ptr := Annotation.tail (Annotation.tail (Annotation.tail (headEq (Δ := Δ)
    (Cert.header (Exit.neg f) (Active.valAt k N v pc t src) (Nested.Right.moved k v t)
      (Nested.Right.renew k v q (specialNote k N src.log (debit src.board) pc t) (specialRef L f)
        (Env.obj t) (Series.body k N src.log (debit src.board) .zero 1) .zero
        (time k N src.log (debit src.board) .zero 0) (time k N src.log (debit src.board) .zero 1) N
        (Grid.indices (Series.handle k N src.log (debit src.board) .zero 0))
        (Grid.indices (Series.handle k N src.log (debit src.board) .zero 1)))) (pair .zero .zero))))
  exact .conjIntro (Left.ReserveCheck.denial old (e.eqTrans ptr)
    (Left.ReserveCheck.pack _ _ _ _ _ _ _ (Left.ReserveCheck.packet _ _ _ _ _ _ _ _ (.conjLeft hit))))
    (Check.denial old (e.eqTrans ptr)
      (Check.pack _ _ _ _ _ _ _ (Check.packet _ _ _ _ _ _ _ _ (.conjRight hit))))

def mode (j : Nat) (k : Nat) (N pc w z F h : Term n) (src : Row n) :
    let t := specialNote k N src.log (debit src.board) pc (triggerFrame (j+1) w z F h)
    Proof Δ (.eq (Service.mode t) (.numeral (j+1))) := by
  let t := specialNote k N src.log (debit src.board) pc (triggerFrame (j+1) w z F h)
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))
  have b := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  have frame := Annotation.head (Annotation.tail b)
  exact Service.large ((mapOne .leftCode (mapOne .pred (mapOne .leftCode frame))).eqTrans
    (Support.Check.savedTag w z h F (j+1)))

def collectionTicket (k : Nat) (N pc w z F h : Term n) (src : Row n)
    (hit : Proof Δ (Cross.saved k N (Pages.Collect.firstPage k N src) (triggerFrame 5 w z F h))) :
    let t := specialNote k N src.log (debit src.board) pc (triggerFrame 5 w z F h)
    let u := Series.body k N src.log (debit src.board) .zero 1
    Proof Δ (.conj (Left.ReserveCheck.atRecord t u) (Check.atRecord k t u)) := by
  have tag := mode (Δ := Δ) 4 k N pc w z F h src
  exact .conjIntro (.impIntro (.impIntro (.absurd (.impElim (Anchor.distinct 5 3 (by decide))
    ((PRA.under _ (PRA.under _ tag.symmEq)).eqTrans assumeEq))))) (Check.trigger pc _ src hit)

def insertTicket (k j : Nat) (ne : j+1 ≠ 5) (N pc w z F h : Term n) (src : Row n)
    (hit : Proof Δ (Left.markedAt src.board z)) :
    let t := specialNote k N src.log (debit src.board) pc (triggerFrame (j+1) w z F h)
    let u := Series.body k N src.log (debit src.board) .zero 1
    Proof Δ (.conj (Left.ReserveCheck.atRecord t u) (Check.atRecord k t u)) := by
  have tag := mode (Δ := Δ) j k N pc w z F h src
  exact .conjIntro (Left.ReserveCheck.trigger k _ N pc w z F h src hit)
    (.impIntro (.impIntro (.absurd (.impElim (Anchor.distinct _ 5 ne)
      ((PRA.under _ (PRA.under _ tag.symmEq)).eqTrans assumeEq)))))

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
