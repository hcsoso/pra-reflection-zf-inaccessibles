import TimeTravelZF.BoundaryTableNestedInsertEdges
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

def interval (k : Nat) (policy : Program 3) (g i p b w j l : Term n) :=
  let src := Batch.Mixed.now k policy g i
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let y := commonFrame k (Batch.Mixed.callerPage k (header g).budget p b) w (width k src.board)
  let s := snapshot k dst.log dst.board
  Formula.conj (boundedEdge s (pt y (plus j .one)) (pt y .zero))
    (boundedEdge s (pt y .zero) (pt y (plus l .one)))

def between (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) (Batch.Mixed.now k policy g i) x)))
    (run : Proof Δ (Batch.Mixed.finishedAt k policy g i p b L))
    (ends : Proof Δ (endpoints k (Batch.Mixed.now k policy g i) x w j l)) :
    Proof Δ (interval k policy g i p b w j l) := by
  let src := Batch.Mixed.now k policy g i
  let v := Batch.Mixed.callerPage k (header g).budget p b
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

def fromEntry (pre : Proof Δ (entry k init rest decide scanner a i x p b table log labels w c y shelf j l))
    (done : Proof Δ (result k init rest decide scanner a i x p b table log pc labels w c y shelf))
    (ends : Proof Δ (endpoints k (Batch.Mixed.now k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i) x w j l)) :
    Proof Δ (interval k (Block.policyAt k init rest decide) (SourceBudget.input k a) i p b w j l) := by
  have cmd := Block.trace (Proof.conjLeft (Proof.conjRight pre))
  have step := Batch.Mixed.insertStep (.conjLeft (.conjLeft (.conjLeft pre))) (.conjLeft (.conjLeft cmd))
    (.conjLeft (.conjRight (.conjRight pre)))
  exact between (.conjRight step) (.conjLeft (.conjLeft (.conjRight done))) ends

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
