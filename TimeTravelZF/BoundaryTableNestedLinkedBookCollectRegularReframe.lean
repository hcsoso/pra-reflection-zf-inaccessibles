import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularContext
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
open Seal.Regular (goal memberFormula memberTree depsCtx stash)
open Seal.Regular.Gate (firstRep)

def reframe (slot : Proof Δ (Travel.slot (Env.obj w) .zero a))
    (call : Proof Δ (ByTable.caller N table s log f x t r v m goal w (Env.obj w))) :
    Proof Δ (ByTable.caller N table s log f x t r v m goal (Seal.Regular.frame a y)
      (Env.obj (Seal.Regular.frame a y))) := by
  have rest := Proof.conjRight call
  have num := (Library.Partial.Walk.codeEq (Δ := Δ) w (Aux.minimal 0)).eqTrans
    (Library.Partial.Walk.codeEq (Seal.Regular.frame a y) (Aux.minimal 0)).symmEq
  exact .conjIntro (.conjLeft call) (.conjIntro (.conjLeft rest)
    (.conjIntro ((Proof.conjLeft (Proof.conjRight rest)).eqTrans num)
      (Seal.Regular.rebindWalk 0 y (Grid.inside slot) (Inputs.value slot) (.conjRight (.conjRight rest)))))

def repack (z : Term n) :=
  Nested.record (packet (note z) (refAt (fst z)) (images (fst z))) (Shelf.saved z)
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)

def negative (a y d c : Term n) :=
  TreeScan.node (Cert.header (Exit.neg goal) d (Seal.Regular.frame a y) (repack (Cert.pointer c))) .zero .zero

def rebuildNegative (slot : Proof Δ (Travel.slot (Env.obj w) .zero a))
    (old : Proof Δ (archived k N table p b log bound w (Exit.neg goal) d c)) :
    Proof Δ (archived k N table p b log bound (Seal.Regular.frame a y) (Exit.neg goal) d (negative a y d c)) := by
  have call := Proof.conjLeft (Nested.denial old)
  have link := Proof.impElim (Proof.conjRight (Nested.take (Parametric.active old))) (headEq (.numeral 8) goal)
  exact Nested.leaf (reframe (y := y) slot call) link

def pairTrees (a y d c m : Term n) := stash (negative a y d c) (memberTree a y m)

def assemble (slot : Proof Δ (Travel.slot (Env.obj w) .zero a))
    (old : Proof Δ (archived k N table p b log bound w (Exit.neg goal) d c))
    (fresh : Proof Δ (membership labels (snapshot k p b) y a m)) :
    Proof Δ (Synthesis.ready k N table p b log bound (Seal.Regular.frame a y) depsCtx
      (stash d m) (pairTrees a y d c m) labels) := by
  let V := Seal.Regular.frame a y
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have left := (Env.readMap reps .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have right := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  have edge := TriggerDraw.shiftEdge left.symmEq right.symmEq (Proof.conjLeft fresh)
  have fact := Ledger.Facts.changeMember left.symmEq right.symmEq (Proof.conjRight fresh)
  have lit : Proof Δ (archived k N table p b log bound V (joinCode 1 .one .zero) m (memberTree a y m)) :=
    Parametric.make (.conjIntro (Nested.positive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))
  have mem := Parametric.relabel (.refl _) Seal.Regular.memberCode.symmEq (.refl _) lit
  have neg := rebuildNegative (y := y) slot old
  have guards := Cutting.guards (Δ := Δ) labels (snapshot k p b) V goal d (repack (Cert.pointer c))
  refine .conjIntro (Shelf.insert (Shelf.insert (Shelf.empty _ _ _ _ _ _ _ _) mem) neg)
    (.conjIntro (.conjIntro (Ledger.Physical.add (Ledger.Physical.add (Ledger.Physical.empty _) ?_) (.conjLeft guards))
      (TreeCheck.add (TreeCheck.add (TreeCheck.empty _ _) ?_) (.conjRight guards)))
      (Deep.add (Deep.add Deep.empty ?_) (Deep.leaf (by decide) (Truth.denial _ _ _))))
  · exact Ledger.Physical.leaf (by decide) (Ledger.Physical.membership edge)
  · exact TreeCheck.leaf (by decide) (Ledger.memberEntry (.conjLeft (.conjRight edge)) fact)
  · exact Deep.graphLeaf (by decide)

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
