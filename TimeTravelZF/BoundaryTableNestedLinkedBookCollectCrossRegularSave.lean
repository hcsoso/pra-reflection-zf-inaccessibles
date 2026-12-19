import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularTrack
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain
open Cutting (memo extended)
def archive (pc F l : Term n)
    (pages : Proof Δ (.eq dst.log (Series.logAt k N src.log (debit src.board) .zero 2)))
    (len : Proof Δ (.eq (size shelf) (size log)))
    (prior : Proof Δ (Scan.holds k labels tape dst.log log shelf))
    (rows : let u := Series.body k N src.log (debit src.board) .zero 1
            Proof Δ (Vault.checked k labels tape (snapshot k dst.log u) w ctx xs cs)) :
    Proof Δ (Scan.holds k labels tape dst.log (extended k N pc F l log w xs ctx src)
      (Travel.snoc shelf cs)) := by
  let t := memo k N pc l w xs src
  let r := reference log F ctx .zero .zero
  let b := debit src.board
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have stamp := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (timeEq _ _ _)
  have pos := (indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ stamp).eqTrans
    (Saved.nextTime k N src.log b .zero 0).symmEq)
  have slot := (mapTwo Lists.lookup pages pos).eqTrans
    (Series.archived (l := 1) (h := 2) k N src.log b .zero (by decide))
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have view := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
  exact Scan.append len prior (Scan.retag (Paste.viewEq k (.refl _) (Inputs.value slot))
    ((Proof.conjLeft view).eqTrans (Annotation.head fields))
    ((Proof.conjLeft (Proof.conjRight view)).eqTrans ref)
    ((Proof.conjRight (Proof.conjRight view)).eqTrans (Annotation.tail fields)) (.refl _) rows)

def saveRows (move : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy g i).log)))
    (pages : Proof Δ (Identity.archive k (Batch.Mixed.now k policy g i).log))
    (store : Proof Δ (Store.holds k (header g).budget table (Batch.Mixed.now k policy g i).log log shelf))
    (book : Proof Δ (Book.holds k labels (Batch.Mixed.now k policy g i).log log shelf))
    (cells : Proof Δ (Scan.holds k labels tape (Batch.Mixed.now k policy g i).log log shelf))
    (src : let r := Batch.Mixed.now k policy g i
           Proof Δ (Unary.tracking k (header g).budget table r.log r.board log bound labels w ctx xs cs))
    (old : let r := Batch.Mixed.now k policy g i
           Proof Δ (Vault.checked k labels tape (snapshot k r.log r.board) w ctx xs cs)) :
    let r := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let N := (header g).budget
    let L := padLabels labels 2
    let H := padLabels tape 2
    let next := extended k N .zero question .zero log w xs ctx r
    Proof Δ (.conj (Scan.holds k L H dst.log next (Travel.snoc shelf cs))
      (Vault.checked k L H (snapshot k dst.log dst.board) w ctx xs cs)) := by
  have rows := bothPages move src old
  let r := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  refine .conjIntro (archive (src := r) (dst := dst) .zero question .zero
    (.conjLeft (.conjRight (.conjRight move))) (.conjLeft store)
    ?_ (.conjLeft rows)) (.conjRight rows)
  refine Vault.grow ?_ (Vault.twice _ _ _) len pages store book
    (Vault.twice _ _ _) (extendBound (Vault.longer _ _) (Vault.longer _ _)) cells
  intro A j x h
  exact Book.pairSlot (PRA.under A move) h

def saveLaw (k : Nat) (policy : Program 3) (g i table log bound labels tape shelf w ctx xs cs : Term n) :=
  let r := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let N := (header g).budget
  let L := padLabels labels 2
  let H := padLabels tape 2
  let next := extended k N .zero question .zero log w xs ctx r
  Formula.imp (Batch.Mixed.pairResult k policy g i)
    (.imp (.eq (size labels) (size r.log))
    (.imp (Identity.archive k r.log)
    (.imp (Store.holds k N table r.log log shelf)
    (.imp (Book.holds k labels r.log log shelf)
    (.imp (Scan.holds k labels tape r.log log shelf)
    (.imp (Unary.tracking k N table r.log r.board log bound labels w ctx xs cs)
    (.imp (Vault.checked k labels tape (snapshot k r.log r.board) w ctx xs cs)
      (.conj (Scan.holds k L H dst.log next (Travel.snoc shelf cs))
        (Vault.checked k L H (snapshot k dst.log dst.board) w ctx xs cs)))))))))

def saveProof (g i table log bound labels tape shelf w ctx xs cs : Term n) :
    Proof Δ (saveLaw k policy g i table log bound labels tape shelf w ctx xs cs) := by
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (saveRows (table := table) (bound := bound)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))))))))

def saveInPRA (k : Nat) (policy : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (saveLaw k policy (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact saveProof _ _ _ _ _ _ _ _ _ _ _ _
end Refill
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
