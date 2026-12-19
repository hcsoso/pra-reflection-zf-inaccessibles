import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinRecord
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



namespace Journal
open Service.Least (Initial.pivotAt Initial.pagesAfter Initial.nextLog Initial.nextTrees Initial.nextValue)
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open RowBatch (kept)
open Ledger.Minimum (savedFrame question)
open Travel (snoc)

variable {ys zs : Term n}

/-- Check the denials at the current snapshot and at the page where
the next marker will save them. No change of owner is needed at save time. -/
def layer (k : Nat) (A : Aux.F)
    (N table p b labels tape w ctx xs cs i log shelf ys zs : Term n) :=
  let q := Series.Dynamic.pagesAt k N p b i
  let v := Service.Least.Initial.pivotAt k N p b i
  let r := Service.Least.Initial.pagesAfter k N p b i
  let j := Term.unary .succ i
  let L := RowBatch.blanks labels i
  let H := RowBatch.blanks tape i
  let y := Minimum.frame w i
  let g := Minimum.contextAt A i
  Formula.conj (assets k N table q v log shelf L H w ctx xs cs)
    (.conj (Vault.checked k L H (snapshot k q v) y g ys zs)
      (Vault.checked k (RowBatch.blanks labels j) (RowBatch.blanks tape j)
        (snapshot k r v) y g ys zs))

def packed (k : Nat) (A : Aux.F) (N table p b labels tape w ctx xs cs i t : Term n) :=
  layer k A N table p b labels tape w ctx xs cs i (bookAt t) (snd t) (tokens t) (proofsAt t)

variable {A₁ : Aux.F}
def transfer (el : Proof Δ (.eq (bookAt t) log)) (es : Proof Δ (.eq (snd t) shelf))
    (ex : Proof Δ (.eq (tokens t) ys)) (ec : Proof Δ (.eq (proofsAt t) zs))
    (old : Proof Δ (layer k A₁ N table p b labels tape w ctx xs cs i log shelf ys zs)) :
    Proof Δ (packed k A₁ N table p b labels tape w ctx xs cs i t) :=
  .conjIntro (reindex (.refl _) (.refl _) el es (.refl _) (.refl _) (.conjLeft old))
    (.conjIntro (Scan.retag (.refl _) (.refl _) (.refl _) ex ec (.conjLeft (.conjRight old)))
      (Scan.retag (.refl _) (.refl _) (.refl _) ex ec (.conjRight (.conjRight old))))

def assemble (eq : Proof Δ (.eq t (Service.Least.Initial.Journal.pack log shelf ys zs)))
    (old : Proof Δ (layer k A₁ N table p b labels tape w ctx xs cs i log shelf ys zs)) :
    Proof Δ (packed k A₁ N table p b labels tape w ctx xs cs i t) :=
  transfer (Annotation.head (Annotation.head eq)) (Annotation.tail eq)
    (Annotation.head (Annotation.tail (Annotation.head eq)))
    (Annotation.tail (Annotation.tail (Annotation.head eq))) old

def beginRun (A : Aux.F)
    (store : Proof Δ (Store.holds k N table p log shelf))
    (book : Proof Δ (Book.holds k labels p log shelf))
    (old : Proof Δ (assets k N table p b log shelf labels tape w ctx xs cs))
    (allow : Proof Δ (Refill.allowed k (Cert.pointer c))) (d : Term n) :
    Proof Δ (packed k A N table p b labels tape w ctx xs cs .zero
      (Service.Least.Drawing.seed A log shelf w d c)) :=
  assemble (.refl _) (.conjIntro (openPage store book old)
    (.conjIntro (seed A _ w _ _ d allow) (seed A _ w _ _ d allow)))

def advanceLayer (A : Aux.F)
    (run : Proof Δ (Service.Least.Drawing.running k scanner A N table p b labels a w i log shelf ys zs))
    (old : Proof Δ (layer k A N table p b labels tape w ctx xs cs i log shelf ys zs)) :
    let j := Term.unary .succ i
    Proof Δ (layer k A N table p b labels tape w ctx xs cs j
      (Service.Least.Initial.nextLog k A N p b log w i ys) (snoc shelf zs)
      (snoc ys (Service.Least.Initial.nextValue k N p b w i ys))
      (Service.Least.Initial.nextTrees k A N p b log w i ys zs)) := by
  have archive₀ := Proof.conjLeft (Proof.conjLeft run)
  have both := Proof.conjRight (Proof.conjRight archive₀)
  have store := Proof.conjLeft both
  have rows := Proof.conjRight (Proof.conjRight run)
  have next := nextPage i store (.conjRight both) (.conjLeft old)
  have past := Proof.conjRight next
  have pages := saveAt A (.conjLeft store) (.conjRight past) (.conjRight (.conjRight old))
  have h := Proof.conjLeft (Proof.conjRight old)
  exact .conjIntro (record _ zs next (fund k A _ _ _ _ _ _ w i ys (.conjLeft past)) pages)
    (.conjIntro (tick A rows h) (tick A rows h))

end Journal
end LeastLeaf
end Numeric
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
