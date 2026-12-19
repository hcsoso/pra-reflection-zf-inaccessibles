import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedTower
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded

structure SourceData where
  parts : Nat → Parts 1
  log : Term 1
  shelf : Term 1

def image (j : Nat) (d : SourceData) : Image where
  ctx := Theory.Compile.base j
  xs := TreeScan.push (rootItem j d.parts).value .zero
  cs := TreeScan.push (rootItem j d.parts).cert .zero
  log := d.log
  shelf := d.shelf

def Item.readAt (g : Term n) (r : Item 1) : Item n := ⟨read g r.value,read g r.cert⟩
def Parts.readAt (g : Term n) (d : Parts 1) : Parts n :=
  ⟨d.ceiling.readAt g,d.insertion.readAt g,d.low.readAt g,d.roofs.readAt g,
    d.collection.readAt g,d.previous.readAt g⟩

theorem readNum (g : Term n) (j : Nat) : read g (.numeral j) = .numeral j := by
  induction j with
  | zero => exact Term.subst_zero _
  | succ j ih =>
    unfold read at *
    rw [Term.numeral,Term.subst_unary,ih]
    rfl

theorem readExtend (g : Term n) (y : Term 1) (j : Nat) :
    read g (extend y j) = extend (read g y) j := by
  unfold extend Env.extended read
  rw [Term.subst_binary,show Term.subst (Fin.cases g Fin.elim0) (.numeral j) = _ from readNum g j]

theorem readBoth (g : Term n) (y : Term 1) (A B : Aux.F) (r q : Item 1) :
    (Item.bothAt y A B r q).readAt g =
      Item.bothAt (read g y) A B (r.readAt g) (q.readAt g) := by
  simp only [Item.readAt,Item.bothAt,read,pairTree,evidencePair,TreeScan.node,Cert.header,
    joinCode,tagTerm,pair,ClosedUse.form,Term.subst_binary,Term.numeral,Term.subst_unary,Term.subst_zero]

theorem readPack (g : Term n) (y t : Term 1) (A : Aux.F) (r : Item 1) :
    (Item.packAt y t A r).readAt g = Item.packAt (read g y) (read g t) A (r.readAt g) := by
  simp only [Item.readAt,Item.packAt,read,objectTree,TreeScan.node,Cert.header,
    tagTerm,pair,ClosedUse.form,Term.subst_binary,Term.numeral,Term.subst_unary,Term.subst_zero]

theorem readLevel (g : Term n) (k : Nat) (y : Term 1) (d : Parts 1) :
    (levelItem k y d).readAt g = levelItem k (read g y) (d.readAt g) := by
  simp only [levelItem,bankItem,readBoth,readPack,readNum,readExtend,Parts.readAt]

theorem readChain (g : Term n) (k : Nat) (d : Nat → Parts 1) (j : Nat) (y : Term 1) :
    (chainItem k d j y).readAt g = chainItem k (fun i => (d i).readAt g) j (read g y) := by
  induction j generalizing y with
  | zero => exact readLevel g k y (d 0)
  | succ j ih =>
    simp only [chainItem,readBoth,readPack,readLevel,readNum,readExtend,ih]
    rfl

theorem readRootItem (g : Term n) (j : Nat) (d : Nat → Parts 1) :
    (rootItem j d).readAt g = rootItem j (fun i => (d i).readAt g) := by
  have h : read g Reindex.emptyFrame = Reindex.emptyFrame := by
    simp only [read,Reindex.emptyFrame,Env.packed,pair,Term.subst_binary,Term.subst_zero]
  simp only [rootItem,readPack,readChain,readExtend,h,readNum]

theorem readBase (g : Term n) (j : Nat) :
    read g (Theory.Compile.base j) = Theory.Compile.base j := by
  simp only [read,Theory.Compile.base,TreeScan.push,ClosedUse.form,Term.subst_binary,Term.subst_zero]

theorem readSingle (g : Term n) (x : Term 1) :
    read g (TreeScan.push x .zero) = TreeScan.push (read g x) .zero := by
  simp only [read,TreeScan.push,Term.subst_binary,Term.subst_zero]

end Loaded
end SetBirth
end Outer
end Vault
end Cross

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
