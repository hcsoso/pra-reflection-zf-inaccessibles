import TimeTravelZF.BoundaryTableNestedLinkedBookCollectTrace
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

namespace Cutting

def memo (k : Nat) (N pc l w deps : Term n) (now : Row n) :=
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := Prefix.Check.body k (Series.body k N now.log b .zero 1)
  let v := Birth.roof (time k N now.log b .zero 0) N (.unary Lists.indices x)
  let mark := Birth.roof (time k N now.log b .zero 1) N (.unary Lists.indices z)
  Annotation.encode x z x v mark u v pc l w deps

def extended (k : Nat) (N pc F l log w xs ctx : Term n) (mid : Row n) :=
  Travel.snoc log (Links.target (memo k N pc l w xs mid) (reference log F ctx .zero .zero))

def savedInputs (step : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) i))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k a) i).log)))
    (src : let g := SourceBudget.input k a
           let r := Batch.Mixed.now k policy g i
           Proof Δ (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs))
    (old : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
           Proof Δ (checks labels (snapshot k r.log r.board) ctx xs cs)) :
    let g := SourceBudget.input k a
    let r := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    let u := Series.body k (header g).budget r.log (debit r.board) .zero 1
    Proof Δ (.conj (Shelf.valid k (header g).budget table dst.log u log bound w ctx xs cs)
      (checks (padLabels labels 2) (snapshot k dst.log u) ctx xs cs)) := by
  have pass := Inputs.previous (Proof.conjLeft step)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have h := Unary.roofs 1 (Unary.charge (.conjIntro state (.conjIntro (Clocked.reached pass)
    (.conjIntro len (.conjIntro src old)))))
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  refine .conjIntro (Fresh.moveRows pages (.refl _) (Shelf.page _ (.conjLeft out))) ?_
  refine Book.preserve ?_ (Unary.synced h) (.conjLeft out) (.conjRight out)
  simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
  exact fun hit => padKeep 1 hit

def save (pc F l : Term n)
    (pages : Proof Δ (.eq dst.log (Series.logAt k N src.log (debit src.board) .zero 2)))
    (store : Proof Δ (Store.holds k N table dst.log log shelf))
    (prior : Proof Δ (Book.holds k labels dst.log log shelf))
    (rows : let u := Series.body k N src.log (debit src.board) .zero 1
            Proof Δ (.conj (Shelf.valid k N table dst.log u log (size log) w ctx xs cs)
              (checks labels (snapshot k dst.log u) ctx xs cs))) :
    let next := extended k N pc F l log w xs ctx src
    Proof Δ (.conj (Store.holds k N table dst.log next (Travel.snoc shelf cs))
      (Book.holds k labels dst.log next (Travel.snoc shelf cs))) := by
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
  refine .conjIntro (Store.appendTarget store (Grid.inside slot)
    (Store.retag (Annotation.head fields) ref (Annotation.tail fields) (.refl _)
      (Store.changeBoard (Inputs.value slot) (.conjLeft rows)))) ?_

  have view := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
  exact Book.append (.conjLeft store) prior (Book.retag
    ((Proof.conjLeft (Proof.conjRight view)).eqTrans ref)
    ((Proof.conjRight (Proof.conjRight view)).eqTrans (Annotation.tail fields)) (.refl _)
    (Tail.change (Paste.viewEq k (.refl _) (Inputs.value slot)) (.conjRight rows)))

end Cutting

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
