import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularWitness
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
open Seal.Regular (question goal depsCtx stash memberTree memberFormula)
open Reindex

def extract (old : Proof Δ (checks labels s depsCtx (stash d m) (pairTrees a y d c m))) :
    Proof Δ (membership labels s y a m) := by
  have slot : Proof Δ (Travel.slot depsCtx .one memberFormula) :=
    Track.behind _ (lookupFirst _ _)
  have inside := Grid.inside slot
  have eq : Proof Δ (.eq (Env.get (pairTrees a y d c m) .one) (memberTree a y m)) :=
    (Env.next _ _ .zero).eqTrans (Env.first _ _)
  have phys := Inputs.change (.refl _) (.refl _) eq (Inputs.atRow (Proof.conjLeft old) inside)
  have tree := Inputs.change (.refl _) (.refl _) eq (Inputs.atRow (Proof.conjRight old) inside)
  have guards : Proof Δ (Head.guards labels s (memberTree a y m)) :=
    .conjIntro ((Ledger.Physical.testEq _ _ _ _).symmEq.eqTrans phys)
      ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans tree)
  have lit : Proof Δ (Nested.tree 0 .zero .zero .zero .zero s .zero .zero
      (Seal.Regular.frame a y) (joinCode 1 .one .zero) m (memberTree a y m)) :=
    Parametric.make (.conjIntro (Nested.positive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have left := (Env.readMap reps .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have right := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  exact Regular.literal lit guards left right

def conflict (k : Nat) (N table p b log labels a y d m c x z : Term n) :=
  Synthesis.ready k N table p b log (size log) (Seal.Regular.frame a y) (TreeScan.push goal depsCtx)
    (TreeScan.push (argument y m x) (stash d m))
    (TreeScan.push (witness (Seal.Regular.frame a y) y m x z) (pairTrees a y d c m)) labels

def closePair (target : Term n)
    (old : Proof Δ (Synthesis.ready k N table p b log (size log) (Seal.Regular.frame a y) depsCtx
      (stash d m) (pairTrees a y d c m) labels))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k p b)))
    (call : Proof Δ (archived k N table p b (Travel.snoc log target) (size (Travel.snoc log target))
      (Seal.Regular.frame a y) (Exit.neg question) x z)) :
    Proof Δ (conflict k N table p b (Travel.snoc log target) labels a y d m c x z) := by
  have chk := Proof.conjLeft (Proof.conjRight old)
  have mem := extract (a := a) (y := y) (c := c) (d := d) (m := m) chk
  have self := Color.Checked.read diag (Proof.conjLeft (Proof.conjLeft mem))
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have slot : Proof Δ (Travel.slot (Env.obj (Seal.Regular.frame a y)) .zero a) :=
    (mapTwo Lists.lookup reps (.refl _)).eqTrans (lookupFirst _ _)
  have top := pack slot call self mem
  have guards := Proof.conjLeft (Proof.conjRight top)
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log target).symmEq (.refl _)
    (withinNext (withinSelf (size log)))
  exact .conjIntro (Shelf.insert (Shelf.increase le (Shelf.extendLog target (.conjLeft old))) (.conjLeft top))
    (.conjIntro (.conjIntro (Ledger.Physical.add (.conjLeft chk) (.conjLeft guards))
      (TreeCheck.add (.conjRight chk) (.conjRight guards)))
      (Deep.add (.conjRight (.conjRight old)) (.conjRight (.conjRight top))))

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
