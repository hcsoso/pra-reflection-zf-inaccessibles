import TimeTravelZF.BoundaryTableNestedLinkedBookCollectPositive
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

namespace Unary

def tracking (k : Nat) (N table p b log bound labels w ctx xs cs : Term n) :=
  Formula.conj (Identity.state k p b) (.conj (Inputs.inRange p .zero)
    (.conj (.eq (size labels) (size p)) (.conj (Shelf.valid k N table p b log bound w ctx xs cs)
      (checks labels (snapshot k p b) ctx xs cs))))

def synced (h : Proof Δ (tracking k N table p b log bound labels w ctx xs cs)) :
    Proof Δ (Ledger.Stay.synced labels (snapshot k p b)) :=
  syncSaved (.conjLeft (.conjRight (.conjRight h))) (.conjLeft (.conjRight h))
    (.conjLeft (.conjLeft h))

def transfer (h : Proof Δ (tracking k N table p b log bound labels w ctx xs cs))
    (pre : Ledger.Stay.Prefix (rise (snapshot k p b)) (rise t))
    (move : Ledger.Seal.Geometry.Moves (rise (snapshot k p b)) (rise t))
    (grow : Ledger.Extends (rise labels) (rise L)) :
    Proof Δ (checks L t ctx xs cs) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have src := Proof.conjLeft data
  have old := Proof.conjRight data
  have retain : Ledger.PacketPhysicalRows.Raised (snapshot k p b) t :=
    fun hit => Ledger.Physical.liftEntry move.same move.edge hit
  exact .conjIntro (Ledger.PacketPhysicalRows.rows retain src (.conjLeft old))
    (Ledger.PacketStay.rows pre grow src (synced h) (.conjRight old))

def charge (h : Proof Δ (tracking k N table p b log bound labels w ctx xs cs)) :
    Proof Δ (tracking k N table p (debit b) log bound labels w ctx xs cs) := by
  have rest := Proof.conjRight (Proof.conjRight h)
  refine .conjIntro (Prefix.Check.debitState (.conjLeft h)) (.conjIntro (.conjLeft (.conjRight h))
    (.conjIntro (.conjLeft rest) (.conjIntro
      (Shelf.rows (.conjLeft (.conjRight rest)) (fun hit => Nested.pay hit)) ?_)))
  refine transfer (t := Preserve.paid k p b) h ?_ ?_ (fun hit => hit)
  · rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact fun hit => Preserve.debitDot hit
  · rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact ⟨fun hit => (Preserve.debitDirected _ _ _).edge hit,fun hit => chargeEdge hit⟩

def append (c i f e : Term n) (h : Proof Δ (tracking k N table p b log bound labels w ctx xs cs)) :
    Proof Δ (tracking k N table (savedPage p b) (afterBirth k N p b c (tag i f e))
      log bound (padLabels labels 1) w ctx xs cs) := by
  have rest := Proof.conjRight (Proof.conjRight h)
  have len := (Labels.padded 1 (Proof.conjLeft rest)).eqTrans (Target.appendSize p b).symmEq
  refine .conjIntro (Identity.append N c i f e (.conjLeft h)) (.conjIntro (Clocked.appended _ _)
    (.conjIntro len (.conjIntro
      (Shelf.rows (.conjLeft (.conjRight rest)) (fun hit => Nested.draw c i f e hit)) ?_)))
  refine transfer (t := Preserve.current k N p b c i f e) h ?_ ?_ ?_
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact fun hit => Preserve.dotSlot _ _ _ _ _ hit
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact ⟨fun hit => (Preserve.directed _ _ _ _ _ _ _ _).edge hit,fun hit => birthEdge _ _ _ _ _ hit⟩
  · simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
    exact fun hit => padKeep 1 hit

def roofs (d : Nat) (h : Proof Δ (tracking k N table p b log bound labels w ctx xs cs)) :
    Proof Δ (tracking k N table (Series.logAt k N p b .zero d) (Series.body k N p b .zero d)
      log bound (padLabels labels d) w ctx xs cs) := by
  induction d with
  | zero => exact h
  | succ j ih =>
    exact append (Series.flag j) .zero .one
      (.binary (Machine.upperEdges k) (Series.body k N p b .zero j) .zero) ih

def carried (step : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) i))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k a) i).log)))
    (src : let g := SourceBudget.input k a
           let r := Batch.Mixed.now k policy g i
           Proof Δ (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs))
    (old : let r := Batch.Mixed.now k policy (SourceBudget.input k a) i
           Proof Δ (checks labels (snapshot k r.log r.board) ctx xs cs)) :
    let g := SourceBudget.input k a
    let r := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (.conj (Shelf.valid k (header g).budget table r.log r.board log bound w ctx xs cs)
      (checks (padLabels labels 2) (snapshot k r.log r.board) ctx xs cs)) := by
  have pass := Inputs.previous (Proof.conjLeft step)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have h := roofs 2 (charge (.conjIntro state (.conjIntro (Clocked.reached pass)
    (.conjIntro len (.conjIntro src old)))))
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have data := Proof.conjRight (Proof.conjRight step)
  have pages := Proof.conjLeft data
  have board := Proof.conjLeft (Proof.conjRight data)
  exact .conjIntro (Shelf.rows (.conjLeft out)
    (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit))
    (Tail.change (Paste.viewEq k pages board) (.conjRight out))

end Unary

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
