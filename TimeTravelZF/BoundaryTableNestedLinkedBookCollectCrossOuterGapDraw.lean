import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGapActions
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
namespace GapLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)
open Theory.Compile.TowerReplay (rules)
open Path.Retain

def codes := [30,31,32]
def plan (rest : Program 3) := GraphLeaf.install rest codes
def chain (rest : Program 3) := extra (GraphLeaf.graph (plan rest))

def issue {d : Nat} (rest : Program 3) (i v g pc w xs cs log shelf : Term n)
    (h : d ∈ codes) (op : Proof Δ (WidthScan.atom d x)) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (tickets (chain rest)) i (pair v q) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) := by
  have range : 30 ≤ d := by simp [codes] at h; omega
  refine (Forward.skip (d₁ := 8) (by omega) _ _ i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.skip (d₁ := 9) (by omega) _ _ i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.skip (d₁ := 27) (by omega) _ _ i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.skip (d₁ := 29) (by omega) _ _ i v g pc w xs cs log shelf op).eqTrans ?_
  exact GraphLeaf.selectTicket rest i v g pc w xs cs log shelf op (GraphLeaf.codes ++ codes)
    (List.mem_append_right _ h)

def play {d : Nat} (h : d ∈ codes)
    (old : Proof Δ (Replay.active k init (issuing k (tickets (chain rest))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (Stock.cellTerm .zero (tagTerm d b) ctx .zero .zero))) :
    Proof Δ (Forward.result k init (chain rest) fallback scanner a i table log labels shelf pc x w ctx xs cs) := by
  have op := Forward.opcode shape
  have range : 30 ≤ d := by simp [codes] at h; omega
  have queued := Forward.queued (by omega) (by omega) (by omega)
    (Proof.conjLeft (Replay.recover old)) shape
  exact Forward.playWith old (Forward.execute (by omega) (by omega) op queued)
    (fun i v g => issue rest i v g pc w xs cs log shelf h op)

namespace Op
def draw {op : Op}
    (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (Replay.active k init (issuing k (tickets (chain rest))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs)) :
    Proof Δ (Forward.result k init (chain rest) fallback scanner a i table log labels shelf pc x w ctx xs cs) := by
  cases op
  case split a =>
    exact GapLeaf.play (d := 30) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 30 (ident (num a))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case make a b =>
    exact GapLeaf.play (d := 31) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 31 (ident (Source.Quote.mk (num a) (num b)))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case read a b =>
    exact GapLeaf.play (d := 32) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 32 (ident (Source.Quote.mk (num a) (num b)))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
end Op

end GapLeaf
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
