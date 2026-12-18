import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularIssue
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
namespace Refill
open Seal.Regular (question depsCtx stash goal firstTwo swapSlots secondSlot renameFirst renameSwap overlap overlapEq)
open ObjectWalk.Joint (mask marked maskPush)
open Cert.Vault.Correspondence (agreement)

def exchange (i : Nat) (y : Term n)
    (point : Proof Δ (.eq (Facts.pt w (.numeral i)) a))
    (valid : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i))) :
    ObjectLift.Bindings Δ firstTwo (swapSlots i)
      (Seal.Regular.frame a y) (Env.extended false w y) := by
  have src := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have dst := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have sm := (mapTwo (Lists.transform (.proj 1)) src (.refl .one)).eqTrans (maskPush _ _)
  have dm := (mapTwo (Lists.transform (.proj 1)) dst (.refl .one)).eqTrans (maskPush _ _)
  constructor
  · intro j
    cases j with
    | zero =>
      exact ((Env.readMap src .zero).eqTrans (Env.first _ _)).eqTrans
        (((Env.readMap dst (.numeral (i+1))).eqTrans (Env.next _ _ (.numeral i))).eqTrans point).symmEq
    | succ _ =>
      exact ((Env.readMap src .one).eqTrans ((Env.next _ _ .zero).eqTrans
        (Env.first _ _))).eqTrans ((Env.readMap dst .zero).eqTrans (Env.first _ _)).symmEq
  · intro j
    cases j with
    | zero =>
      exact ((Env.readMap sm .zero).eqTrans (Env.first _ _)).eqTrans
        ((Env.readMap dm (.numeral (i+1))).eqTrans
          ((Env.next _ _ (.numeral i)).eqTrans (ObjectWalk.Joint.marked valid))).symmEq
    | succ _ =>
      exact (ObjectWalk.Joint.marked (Grid.inside (secondSlot a y))).eqTrans
        ((Env.readMap dm .zero).eqTrans (Env.first _ _)).symmEq

def outgoing (i : Nat) (point : Proof Δ (.eq (Facts.pt w (.numeral i)) a))
    (valid : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i)))
    (stored : Proof Δ (ByTable.caller N table s log f x t r u m question
      (Seal.Regular.frame a y) (Env.obj (Seal.Regular.frame a y)))) :
    let v := Env.extended false w y
    Proof Δ (ByTable.caller N table s log f x t r u m (Seal.Regular.overlap (.numeral i)) v (Env.obj v)) := by
  let v := Env.extended false w y
  let z := Seal.Regular.frame a y
  have step := ObjectLift.both (s := s) (m := m) (f := f)
    (Aux.rawOverlap 0 1) (exchange i y point valid)
  rw [renameFirst, renameSwap] at step
  have rest := Proof.conjRight stored
  have walk := Track.Batch.changeRight (overlapEq i) (step (.conjRight (.conjRight rest)))
  have sig := Signature.objects (Δ := Δ) (Aux.rawOverlap 0 1) (swapSlots i)
  rw [renameSwap] at sig
  have num : Proof Δ (agreement z v question (Seal.Regular.overlap (.numeral i))) :=
    (Library.Partial.Walk.codeEq z (Aux.rawOverlap 0 1)).eqTrans
      ((Library.Partial.Walk.codeEq v (Aux.rawOverlap (i+1) 0)).symmEq.eqTrans
        (Cert.Vault.Frozen.codeEq (w := v) (v := v) (.refl _) (overlapEq i)))
  exact .conjIntro (.conjLeft stored) (.conjIntro (Links.join (.conjLeft rest) (Links.join sig (Links.formulaEq (overlapEq i))))
    (.conjIntro ((Proof.conjLeft (Proof.conjRight rest)).eqTrans num) walk))

def swappedTree (w y x c : Term n) :=
  TreeScan.node (Cert.header (Exit.neg (Seal.Regular.overlap .zero)) x (Env.extended false w y)
    (repack (Cert.pointer c))) .zero .zero

def swap (slot : Proof Δ (Travel.slot (Env.obj w) .zero a))
    (old : Proof Δ (archived k N table p b log bound (Seal.Regular.frame a y) (Exit.neg question) x c)) :
    Proof Δ (archived k N table p b log bound (Env.extended false w y) (Exit.neg (Seal.Regular.overlap .zero)) x
      (swappedTree w y x c)) := by
  have call := Proof.conjLeft (Nested.denial old)
  have link := Proof.impElim (Proof.conjRight (Nested.take (Parametric.active old))) (headEq (.numeral 8) question)
  exact Nested.leaf (outgoing 0 (Inputs.value slot) (Grid.inside slot) call) link

end Refill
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
