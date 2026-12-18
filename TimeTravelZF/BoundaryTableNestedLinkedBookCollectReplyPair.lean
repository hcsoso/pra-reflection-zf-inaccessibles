import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyRight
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

def picture (diag : Proof Δ (Color.Checked.diagonal s))
    (hist : Proof Δ (.eq (Travel.history d) (Grid.indices j)))
    (old : Proof Δ (validAt j i)) (now : Proof Δ (validAt (Travel.Birth.count s) i)) :
    Proof Δ (Seal.atImage s d i i) := by
  have self := Color.Checked.read diag now
  exact Seal.witness ((mapTwo Lists.lookup hist (.refl _)).eqTrans (Travel.Agreement.rangeSlot old))
    (.conjIntro now (.conjIntro now (.conjLeft (.conjRight (.conjRight self)))))

def pairProof (k : Nat) (N p b i j x : Term n) :=
  Seal.code (Series.handle k N p b .zero 0) (Series.handle k N p b .zero 1) i j x

def pairBoard (k : Nat) (N p b : Term n) :=
  snapshot k (Series.logAt k N p b .zero 2) (Series.body k N p b .zero 2)

def midBoard (k : Nat) (N p b : Term n) :=
  snapshot k (Series.logAt k N p b .zero 1) (Series.body k N p b .zero 1)

def sealPair (edge : Proof Δ (boundedEdge (midBoard k N p b) i j))
    (row : Proof Δ (Seal.ticket tape bound (size (Series.logAt k N p b .zero 1)) (Seal.payload i j x))) :
    Proof Δ (Seal.check (pairBoard k N p b) tape bound i j (pairProof k N p b i j x)) := by
  let v := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let A := Reserve.time k N p b .zero 0
  let B := Reserve.time k N p b .zero 1
  let s := pairBoard k N p b
  have link := ChoiceBatch.unpack (ChoiceBatch.register (Δ := Δ) k N p b .zero 0 (.refl _) (.refl _))
  have ds := Prefix.Check.dotsEq (Δ := Δ) (archive k (Series.logAt k N p b .zero 2)) k
    (Series.body k N p b .zero 2)
  have last : Proof Δ (.eq (Grid.indices z) (snoc (Grid.indices v) v)) :=
    (mapOne Lists.indices (Series.next k N p b .zero 0)).eqTrans (Travel.Birth.rangeNext _)
  have loc : Travel.Located Δ s v z v (Opening.Birth.roof A N (Grid.indices v)) (Opening.Birth.roof B N (Grid.indices z)) :=
    ⟨readRoof ds link.key, readRoof ds link.marker, physicalMarker _ _ _ (.refl _) last⟩
  have diag := Reflexivity.roofs (Δ := Δ) k N p b .zero 1
  have now := birthEdge N (Series.flag 1) .zero .one
    (.binary (Machine.upperEdges k) (Series.body k N p b .zero 1) .zero) edge
  have len := Prefix.Check.countEq (Δ := Δ) (archive k (Series.logAt k N p b .zero 1)) k
    (Series.body k N p b .zero 1)
  have l := picture diag (historyEq B N (Grid.indices z)) (replaceBound len (.refl _) (Proof.conjLeft edge))
    (Proof.conjLeft now)
  have r := picture diag (historyEq B N (Grid.indices z))
    (replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight edge))) (Proof.conjLeft (Proof.conjRight now))
  have head : Proof Δ (.eq i (fst (Seal.payload i j x))) := (pairFields.left _ _).symmEq
  have tail : Proof Δ (.eq j (fst (snd (Seal.payload i j x)))) :=
    (Annotation.head (pairFields.right i (pair j x))).symmEq
  exact Seal.pack (.refl _) (Seal.writeLoc loc)
    (.conjIntro (Seal.moveImage (.refl _) head l) (Seal.moveImage (.refl _) tail r))
    (Seal.reticket (timeEq _ _ _).symmEq (.refl _) row)

end Ticket
end SetReply
end Replay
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
