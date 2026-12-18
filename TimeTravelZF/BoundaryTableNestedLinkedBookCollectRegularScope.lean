import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularFirst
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
namespace Regular
namespace Initial
open Reindex

def changeSource (eq : Proof Δ (.eq f h))
    (old : Proof Δ (ObjectWalk.Joint.inScope f g x y)) :
    Proof Δ (ObjectWalk.Joint.inScope h g x y) :=
  (mapTwo (paramCourse ObjectWalk.step)
    (mapTwo .pairCode (mapTwo .pairCode eq.symmEq eq.symmEq) (.refl _))
    (mapTwo .pairCode eq.symmEq (.refl _))).eqTrans old

/-- The denial itself certifies the slot of the set. Read the right operand
of the first membership atom in the masked comparison, under its binder. -/
def rangeOfScope (same : Proof Δ (Links.compatible f (Seal.Regular.target j)))
    (scope : Proof Δ (ObjectWalk.Joint.inScope f (Seal.Regular.target j) x y)) :
    Proof Δ (Inputs.inRange y j) := by
  let A := joinCode 1 .zero (plus j .one)
  let B := Exit.neg (Seal.Regular.overlap j)
  have tag : Proof Δ (.eq (hd f) (.numeral 10)) :=
    (Proof.conjLeft (Links.weak same)).eqTrans (headEq _ _)
  have outer := Cert.Transport.unpackTag tag
  have body : Proof Δ (Links.compatible (tl f) (joinCode 9 A B)) :=
    Signature.unbind (Links.join (Links.formulaEq outer.symmEq) same)
  have split := Cert.exposePair ((Proof.conjLeft (Links.weak body)).eqTrans (headEq _ _))
  have both := Cert.ordered (Links.join (Links.formulaEq split.symmEq) body)
  have atom := Proof.conjLeft both
  have head : Proof Δ (.eq (hd (lhs (tl f))) (.numeral 1)) :=
    (Proof.conjLeft (Links.weak atom)).eqTrans (headEq _ _)
  have opened := ObjectWalk.Joint.openScope .zero .zero (changeSource outer scope)
  have left := Proof.conjLeft (ObjectWalk.Pass.underBoth (changeSource split opened))
  have pair := Ledger.Facts.pairPoints (by decide : 1 ≤ 2) left head
  have used := Proof.conjRight (ObjectWalk.Joint.forced (Proof.conjRight pair))
  have slot := ObjectWalk.Joint.present used
  have eq := (ProofTree.rightField (Δ := Δ) 1 .zero (plus j .one)).eqTrans
    ((addSucc j .zero).eqTrans (mapOne .succ (addZero _)))
  exact Inst.strip (replaceBound (sizeCons _ _) (mapOne .succ eq) slot)

def rangeOfDenial (old : Proof Δ (archived k N table p b log bound w
    (Exit.neg (Seal.Regular.target j)) d c)) :
    Proof Δ (Inputs.inRange (Env.obj w) j) := by
  have call := Proof.conjLeft (Nested.denial old)
  have rest := Proof.conjRight call
  exact rangeOfScope (.conjLeft rest) (.conjRight (.conjRight (.conjRight rest)))

end Initial
end Regular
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
