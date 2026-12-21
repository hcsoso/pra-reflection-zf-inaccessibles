import TimeTravelZF.CertificateSessionInsertTrees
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

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairStep renaming result → pairData
set_option maxHeartbeats 3000000
namespace InsertRows
variable {v₁ v₂ v₃ v₄ : Term n}
open Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit

variable {firstRow secondRow : Term n}

def pairMove (step : Proof Δ (pairData k g firstRow secondRow))
    (old : Proof Δ (atRow k (Generate.decode firstRow) x y)) :
    Proof Δ (atRow k (Generate.decode secondRow) x y) := by
  let src := Generate.decode firstRow
  let N := (header g).budget
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  have first := birthEdge N (Series.flag 0) .zero .one (.binary (Machine.upperEdges k) b .zero) (chargeEdge old)
  have second := birthEdge N (Series.flag 1) .zero .one (.binary (Machine.upperEdges k) u .zero) first
  have eq := step
  exact Travel.Birth.moveEdge (Paste.viewEq k (.conjLeft eq) (.conjLeft (.conjRight eq))) second

def travel (step : Proof Δ (SetArrival.landed k g v₃ v₄ Z))
    (old : Proof Δ (atRow k (Generate.decode v₃) x y)) :
    let v := Shelf.saved Z
    Proof Δ (atRow k (Generate.decode v₄) (Merge.image k v x) (Merge.image k v y)) := by
  let v := Shelf.saved Z
  let q := trip (header g).budget Z
  have eq := Proof.conjRight step
  exact Travel.Birth.moveEdge (Paste.viewEq k (.conjLeft eq) (.conjLeft (.conjRight eq)))
    (Paste.copyEdge v q old)

def follow (leftStep : Proof Δ (pairData k g v₁ v₂))
    (rightStep : Proof Δ (pairData k g v₂ v₃))
    (returned : Proof Δ (SetArrival.landed k g v₃ v₄ Z))
    (old : Proof Δ (atRow k (Generate.decode v₁) x y)) :
    let v := Shelf.saved Z
    Proof Δ (atRow k (Generate.decode v₄) (Merge.image k v x) (Merge.image k v y)) :=
  travel returned
    (pairMove rightStep (pairMove leftStep old))

def interval (k : Nat) (v₀ v₄ Z w j l : Term n) :=
  let src := Generate.decode v₀
  let dst := Generate.decode v₄
  let y := commonFrame k (Shelf.saved Z) w (width k src.board)
  let s := snapshot k dst.log dst.board
  Formula.conj (boundedEdge s (pt y (plus j .one)) (pt y .zero))
    (boundedEdge s (pt y .zero) (pt y (plus l .one)))

def between (step : Proof Δ (matchesRow (Generate.decode v₁)
      (History.Insertion.issue k (header g) (Generate.decode v₀) x)))
    (leftStep : Proof Δ (pairData k g v₁ v₂))
    (rightStep : Proof Δ (pairData k g v₂ v₃))
    (returned : Proof Δ (SetArrival.landed k g v₃ v₄ Z))
    (ends : Proof Δ (endpoints k (Generate.decode v₀) x w j l)) :
    Proof Δ (interval k v₀ v₄ Z w j l) := by
  let src := Generate.decode v₀
  let v := Shelf.saved Z
  let u := Merge.image k v (width k src.board)
  let env := Nested.Right.moved k v w
  have h₁ := Proof.conjRight ends
  have h₂ := Proof.conjRight h₁
  have h₃ := Proof.conjRight h₂
  have arrows := born step (.conjLeft h₃) (.conjRight h₃)
  have left := follow leftStep rightStep returned (.conjLeft arrows)
  have right := follow leftStep rightStep returned (.conjRight arrows)
  have lo := (mapTwo (Machine.Trip.shift k) (Proof.conjLeft h₂) (.refl (Merge.count v))).eqTrans
    ((Paste.point k v (Inputs.available (.conjLeft ends))).eqTrans (TriggerDraw.boundOld env u j).symmEq)
  have hi := (Paste.point k v (Inputs.available (Proof.conjLeft h₁))).eqTrans
    (TriggerDraw.boundOld env u l).symmEq
  have mid := (TriggerDraw.boundNew (Δ := Δ) env u).symmEq
  exact .conjIntro (Paste.reindex lo mid left) (Paste.reindex mid hi right)

def finalLog (k : Nat) (g v₁ v₂ log pc w c : Term n) (src : Row n) :=
  let N := (header g).budget
  let v := width k src.board
  let h := size src.log
  let first := Generate.decode v₁
  let second := Generate.decode v₂
  let log₁ := nextLog k N log (leftHole c) first.log (debit first.board) pc (triggerFrame 3 w v c h)
  nextLog k N log₁ (rightHole c) second.log (debit second.board) pc (triggerFrame 4 w v c h)

def joined (k : Nat) (g v₀ v₁ v₂ v₄ Z table log pc w c : Term n) :=
  let N := (header g).budget
  let src := Generate.decode v₀
  let first := Generate.decode v₁
  let second := Generate.decode v₂
  let dst := Generate.decode v₄
  let v := Shelf.saved Z
  let q := trip N Z
  let z := width k src.board
  let h := size src.log
  let u := triggerFrame 3 w z c h
  let d := triggerFrame 4 w z c h
  let mid := nextLog k N log (leftHole c) first.log (debit first.board) pc u
  let out := finalLog k g v₁ v₂ log pc w c src
  let y := commonFrame k v w z
  let value := evidencePair (valAt k N v pc u first) (valAt k N v pc d second)
  let cert₁ := retarget k N v q log (leftHole c) pc u y first
  let cert₂ := retarget k N v q mid (rightHole c) pc d y second
  Formula.conj (Travel.Agreement.agrees (snapshot k dst.log dst.board) (Merge.image k v z) (Merge.image k v z))
    (archived k N table dst.log dst.board out (size out) y (inner c) value
      (TreeScan.node (Cert.header (inner c) value y .zero) cert₁ cert₂))

def unite (e : Proof Δ (trees k g v₀ v₁ v₂ v₄ Z table log pc w c))
    (fit : Proof Δ (fitsAt d c))
    (board : Proof Δ (Ledger.Floyd.boardClosed (snapshot k
      (Generate.decode v₄).log
      (Generate.decode v₄).board))) :
    Proof Δ (joined k g v₀ v₁ v₂ v₄ Z table log pc w c) := by
  let src := Generate.decode v₀
  let v := Shelf.saved Z
  let z := width k src.board
  let h := size src.log
  have l := rebind (Proof.conjLeft (Proof.conjRight e)) board (objects k v w z h c 3)
    (TriggerDraw.leftIndependent _ fit)
  have r := rebind (Proof.conjRight (Proof.conjRight e)) board (objects k v w z h c 4)
    (TriggerDraw.rightIndependent _ fit)
  have live := Active.self 3 (Proof.conjLeft (Proof.conjLeft e))
  exact .conjIntro live (Nested.combine .zero l r)


end InsertRows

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
