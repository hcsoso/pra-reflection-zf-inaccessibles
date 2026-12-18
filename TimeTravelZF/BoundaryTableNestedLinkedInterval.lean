import TimeTravelZF.BoundaryTableNestedLinkedNumbers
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

def travel (step : Proof Δ (Batch.Mixed.Linked.landed k policy g i (keyDot (note Z)) (markDot (note Z)) (Shelf.saved Z) (Annotation.origin (note Z))
    (levelAt Z) (Shelf.first Z) (Shelf.second Z) (amountAt Z) (historyA Z) (historyB Z)))
    (old : Proof Δ (atRow k (Batch.Mixed.now k policy g i) x y)) :
    let v := Shelf.saved Z
    Proof Δ (atRow k (Batch.Mixed.now k policy g (.unary .succ i)) (Merge.image k v x) (Merge.image k v y)) := by
  let v := Shelf.saved Z
  let q := trip (header g).budget Z
  have eq := Proof.conjRight (Proof.conjRight step)
  exact Travel.Birth.moveEdge (Paste.viewEq k (.conjLeft eq) (.conjLeft (.conjRight eq)))
    (Paste.copyEdge v q old)

def follow (run : Proof Δ (Batch.Mixed.Linked.post k policy g i (keyDot (note Z)) (markDot (note Z)) (Shelf.saved Z) (Annotation.origin (note Z))
    (levelAt Z) (Shelf.first Z) (Shelf.second Z) (amountAt Z) (historyA Z) (historyB Z)))
    (old : Proof Δ (atRow k (Batch.Mixed.now k policy g (.unary .succ i)) x y)) :
    let v := Shelf.saved Z
    Proof Δ (atRow k (Batch.Mixed.now k policy g (Ordinary.bump 4 i)) (Merge.image k v x) (Merge.image k v y)) :=
  travel (.conjRight (.conjRight run))
    (pairMove (.conjLeft (.conjRight run)) (pairMove (.conjLeft run) old))

def interval (k : Nat) (policy : Program 3) (g i Z w j l : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let y := commonFrame k (Shelf.saved Z) w (width k src.board)
  let s := snapshot k dst.log dst.board
  Formula.conj (boundedEdge s (pt y (plus j .one)) (pt y .zero))
    (boundedEdge s (pt y .zero) (pt y (plus l .one)))

def between (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) (Batch.Mixed.now k policy g i) x)))
    (run : Proof Δ (Batch.Mixed.Linked.post k policy g i (keyDot (note Z)) (markDot (note Z)) (Shelf.saved Z) (Annotation.origin (note Z))
    (levelAt Z) (Shelf.first Z) (Shelf.second Z) (amountAt Z) (historyA Z) (historyB Z)))
    (ends : Proof Δ (endpoints k (Batch.Mixed.now k policy g i) x w j l)) :
    Proof Δ (interval k policy g i Z w j l) := by
  let src := Batch.Mixed.now k policy g i
  let v := Shelf.saved Z
  let u := Merge.image k v (width k src.board)
  let env := Nested.Right.moved k v w
  have h₁ := Proof.conjRight ends
  have h₂ := Proof.conjRight h₁
  have h₃ := Proof.conjRight h₂
  have arrows := born step (.conjLeft h₃) (.conjRight h₃)
  have left := follow run (.conjLeft arrows)
  have right := follow run (.conjRight arrows)
  have lo := (mapTwo (Machine.Trip.shift k) (Proof.conjLeft h₂) (.refl (Merge.count v))).eqTrans
    ((Paste.point k v (Inputs.available (.conjLeft ends))).eqTrans (TriggerDraw.boundOld env u j).symmEq)
  have hi := (Paste.point k v (Inputs.available (Proof.conjLeft h₁))).eqTrans
    (TriggerDraw.boundOld env u l).symmEq
  have mid := (TriggerDraw.boundNew (Δ := Δ) env u).symmEq
  exact .conjIntro (Paste.reindex lo mid left) (Paste.reindex mid hi right)

def joined (k : Nat) (policy : Program 3) (g i Z table log pc w c : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let v := Shelf.saved Z
  let q := trip N Z
  let z := width k src.board
  let h := size src.log
  let u := triggerFrame 3 w z c h
  let d := triggerFrame 4 w z c h
  let mid := nextLog k N log (leftHole c) first.log (debit first.board) pc u
  let out := finalLog k policy g i log pc w c src
  let y := commonFrame k v w z
  let value := evidencePair (valAt k N v pc u first) (valAt k N v pc d second)
  let cert₁ := retarget k N v q log (leftHole c) pc u y first
  let cert₂ := retarget k N v q mid (rightHole c) pc d y second
  Formula.conj (Travel.Agreement.agrees (snapshot k dst.log dst.board) (Merge.image k v z) (Merge.image k v z))
    (archived k N table dst.log dst.board out (size out) y (inner c) value
      (TreeScan.node (Cert.header (inner c) value y .zero) cert₁ cert₂))

def unite (e : Proof Δ (trees k policy g i Z table log pc w c))
    (fit : Proof Δ (fitsAt d c))
    (board : Proof Δ (Ledger.Floyd.boardClosed (snapshot k
      (Batch.Mixed.now k policy g (Ordinary.bump 4 i)).log
      (Batch.Mixed.now k policy g (Ordinary.bump 4 i)).board))) :
    Proof Δ (joined k policy g i Z table log pc w c) := by
  let src := Batch.Mixed.now k policy g i
  let v := Shelf.saved Z
  let z := width k src.board
  let h := size src.log
  have l := rebind (Proof.conjLeft (Proof.conjRight e)) board (objects k v w z h c 3)
    (TriggerDraw.leftIndependent _ fit)
  have r := rebind (Proof.conjRight (Proof.conjRight e)) board (objects k v w z h c 4)
    (TriggerDraw.rightIndependent _ fit)
  have live := Active.self 3 (Proof.conjLeft (Proof.conjLeft e))
  exact .conjIntro live (Nested.combine .zero l r)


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
