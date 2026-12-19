import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftParams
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

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

open Prefix.Check (paged)
variable {ar bound : Term n}

def witness (u a v z : Term n)
    (src : Proof Δ (inBoard k u i))
    (edge : Proof Δ (mem (Permanent.down u) (pair i j)))
    (hit : Proof Δ (Travel.slot (Return.history d) i r))
    (same : Proof Δ (boundedSame (paged ar k b) r x)) :
    let q := Travel.fields a d v j z
    Proof Δ (Travel.Agreement.agrees (Paste.state k ar u b q) i (Merge.image k u x)) := by
  let q := Travel.fields a d v j z
  have fit := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Proof.conjLeft same)
  have first := OrdinaryCall.joinedAgreement ar src fit (Merge.viaLower a v z src fit hit edge)
  have next := Nested.Right.Atoms.same u a d v j z same
  have closed := Paste.physical (Δ := Δ) k ar u b q
  have fwd := Proof.conjRight (Proof.conjRight next)
  have back := Ledger.Floyd.Symmetry.read (Proof.conjLeft (Proof.conjRight closed)) fwd
  exact Seal.LeftPlan.chain (.conjLeft closed) first
    (.conjIntro (.conjLeft next) (.conjIntro (.conjLeft (.conjRight next)) (.conjIntro fwd back)))

def fromImage (u a v z : Term n)
    (guard : Proof Δ (strong k (paged ar k b) tape bound x y e))
    (pos : Proof Δ (inBoard k u (Seal.Match.member e)))
    (edge : Proof Δ (mem (Permanent.down u) (pair (Seal.Match.member e) (Seal.Match.pivot e)))) :
    let q := Travel.fields a (physical k b (fst (rhs e))) v (Seal.Match.pivot e) z
    Proof Δ (Travel.Agreement.agrees (Paste.state k ar u b q)
      (Seal.Match.member e) (Merge.image k u x)) := by
  have check := Proof.conjLeft guard
  have live := Seal.readLoc (Proof.conjLeft (Proof.conjRight check))
  have loc := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight check)))
  have raw := inspect live.mark (Proof.conjRight (Proof.conjRight guard))
  have hist := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight raw)))
  have hit := (mapTwo Lists.lookup hist (.refl _)).eqTrans (Proof.conjLeft loc)
  exact witness u a v z pos edge hit (.conjRight loc)

def archivedPage (past : Proof Δ (Travel.slot (archive k p) t u)) :
    Proof Δ (.eq (Prefix.Check.body k (Env.get p t)) u) := by
  have len := replaceBound (View.mappedSize _ _ _) (.refl _) (Grid.inside past)
  have hit := Inputs.available (g := p) (i := t) len
  exact (pageEq k _).symmEq.eqTrans ((Inputs.value (mappedSlot (pageReader k) .zero hit)).symmEq.eqTrans
    (Inputs.value past))

def lowerEdge (page : Proof Δ (.eq (Prefix.Check.body k b) u))
    (edge : Proof Δ (mem (Anchor.pastDown u) (pair i j))) :
    Proof Δ (mem (Permanent.down b) (pair i j)) := by
  have eq := Annotation.head (Annotation.tail page.symmEq)
  exact changeMem (mapOne .rightCode eq.symmEq) edge

end Left
end MobilePair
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
