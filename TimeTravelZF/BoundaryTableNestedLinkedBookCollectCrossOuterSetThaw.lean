import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetScan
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

def insertTail (pre : Proof Δ (Selected.entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs))
    (book : Proof Δ (Book.current k init rest decide a i labels log shelf))
    (cells : Proof Δ (Vault.current k (Block.policyAt k init rest decide) a i labels tape log shelf)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g i
    let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
    let c := bodyArg x
    let L := labelsAfter labels w c
    let H := padLabels tape 7
    let z := keyAt x ctx cs
    let pool := padLabels shelf 2
    Proof Δ (.conj (Scan.holds k L H dst.log (finalLog k pol g i log pc w c src) pool)
      (Vault.checked k L H (snapshot k dst.log dst.board) (ProofTree.Context.resume (note z))
        (savedCtx z) (savedXs z) (savedTrees pool z))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have done := Selected.resume pre
  have path := Proof.conjLeft (Proof.conjLeft done)
  have run := Proof.conjLeft (Proof.conjRight path)
  have ready := Proof.conjLeft (Proof.conjRight done)
  have cur := Proof.conjLeft ready
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur)))
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have caller := Proof.conjRight (Proof.conjRight done)
  have hit := Proof.conjLeft caller
  have slot := Proof.conjLeft (Proof.conjRight hit)
  have neg := Selected.evidenceAt pre path
  have out := Book.through pc w (bodyArg x) (.conjLeft path) run (.conjLeft pre) rfl book
  have scan := insertion pc w (bodyArg x) (.conjLeft path) run (.conjLeft pre) rfl book cells
  exact .conjIntro scan (Vault.thawAt (policy := pol) (g := g) (i := Ordinary.bump 3 i)
    (.conjRight neg) (.conjRight (.conjRight run)) hit (.conjLeft (.conjRight caller))
    len (.conjRight id) (Book.lookup out slot) (Scan.lookup scan slot))

def collectTail
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (cells : Proof Δ (Vault.current k (Block.policyAt k init rest decide) a i labels tape log shelf))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
    let L := padLabels labels 7
    let H := padLabels tape 7
    let z := Collection.ticket x ctx cs
    let pool := snoc shelf .zero
    Proof Δ (.conj (Scan.holds k L H dst.log (logAt k init rest decide a i pc x log w) pool)
      (Vault.checked k L H (snapshot k dst.log dst.board) (ProofTree.Context.resume (note z))
        (savedCtx z) (savedXs z) (savedTrees pool z))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have trace := Proof.conjLeft (Proof.conjRight (Collection.run pre en))
  have neg := Collection.evidence pre en
  have ret := Proof.conjRight (Proof.conjRight trace)
  have history := recoverHistory pre en
  have ready := Proof.conjLeft history
  have book := Proof.conjLeft (Proof.conjRight history)
  have caller := Proof.conjRight (Proof.conjRight (Proof.conjRight history))
  have hit := Proof.conjLeft caller
  have store := Proof.conjLeft (Proof.conjRight caller)
  have cur := Proof.conjLeft ready
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur)))
  have scan := collection pre cells en
  have slot := Proof.conjLeft (Proof.conjRight hit)
  exact .conjIntro scan (Vault.thawAt (policy := pol) (g := g) (i := Ordinary.bump 3 i)
    (.conjRight neg) ret hit store len (.conjRight id) (Book.lookup book slot) (Scan.lookup scan slot))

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
