import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastIssue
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

namespace Service
namespace Least
namespace Drawing
namespace Route
open Travel.Funding (terminal)
variable {other alternate fallback : Program 3} {next : Term n}

namespace Apart
open Source.Quote (lit form mk)
open TreeScan.Library.Encode (tag ident args)
open Lowering (fixed)
variable {p₁ p₂ p₃ p₄ : Program 2}

def different {i j : Nat} (ne : i ≠ j)
    (h : Proof Δ (.eq (val (Lowering.fixed i p₁)) (val (Lowering.fixed j p₂)))) : Proof Δ .falsum := by
  have e := (TreeScan.Library.Encode.tag i (TreeScan.Library.Encode.ident p₁)).symmEq.eqTrans (h.eqTrans (TreeScan.Library.Encode.tag j (TreeScan.Library.Encode.ident p₂)))
  exact .impElim (Anchor.distinct i j ne) ((headEq _ _).symmEq.eqTrans
    ((mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)))

def body {i : Nat} (h : Proof Δ (.eq (val (Lowering.fixed i p₁)) (val (Lowering.fixed i p₂)))) :
    Proof Δ (.eq (val p₁) (val p₂)) := by
  have e := (TreeScan.Library.Encode.tag i (TreeScan.Library.Encode.ident p₁)).symmEq.eqTrans (h.eqTrans (TreeScan.Library.Encode.tag i (TreeScan.Library.Encode.ident p₂)))
  exact (tailEq _ _).symmEq.eqTrans ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _))

def left (h : Proof Δ (.eq (val (mk p₁ p₂)) (val (mk p₃ p₄)))) :
    Proof Δ (.eq (val p₁) (val p₃)) := by
  have e := (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident p₁) (TreeScan.Library.Encode.ident p₂)).symmEq.eqTrans (h.eqTrans (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident p₃) (TreeScan.Library.Encode.ident p₄)))
  exact (pairFields.left _ _).symmEq.eqTrans ((mapOne .leftCode e).eqTrans (pairFields.left _ _))

def right (h : Proof Δ (.eq (val (mk p₁ p₂)) (val (mk p₃ p₄)))) :
    Proof Δ (.eq (val p₂) (val p₄)) := by
  have e := (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident p₁) (TreeScan.Library.Encode.ident p₂)).symmEq.eqTrans (h.eqTrans (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident p₃) (TreeScan.Library.Encode.ident p₄)))
  exact (pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode e).eqTrans (pairFields.right _ _))

def index {i j : Nat} (ne : i ≠ j) (h : Proof Δ (.eq (val (lit i)) (val (lit j)))) :
    Proof Δ .falsum :=
  .impElim (Anchor.distinct i j ne)
    ((numeralEquation TreeScan.Library.Encode.args i).symmEq.eqTrans (h.eqTrans (numeralEquation TreeScan.Library.Encode.args j)))

def number (u v : Aux.Num) (ne : u ≠ v)
    (h : Proof Δ (.eq (val (num u)) (val (num v)))) : Proof Δ .falsum := by
  cases u <;> cases v <;> simp only [num] at h
  all_goals try exact different (p₁ := _) (p₂ := _) (by decide) h
  · exact index (fun e => ne (by rw [e])) (body h)
  · exact False.elim (ne rfl)
  · rename_i u v
    exact number u v (fun e => ne (by rw [e])) (body h)
  all_goals
    rename_i u w v z
    by_cases e : u = v
    · exact number w z (fun f => ne (by rw [e,f])) (right (body h))
    · exact number u v e (left (body h))

end Apart
end Route
end Drawing
end Least
end Service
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
