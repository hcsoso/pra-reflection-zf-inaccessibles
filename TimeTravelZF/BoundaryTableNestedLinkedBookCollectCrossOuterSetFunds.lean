import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetReserve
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

def seven (l : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ i))
      (History.Insertion.issue k (header (SourceBudget.input k a))
        (Batch.Mixed.now k policy (SourceBudget.input k a) i) x)))
    (post : Proof Δ (Batch.Mixed.Linked.post k policy (SourceBudget.input k a) i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)))
    (old : Proof Δ (fundedPages k labels tape (header (SourceBudget.input k a)).budget (Batch.Mixed.now k policy (SourceBudget.input k a) i).log table log)) :
    Proof Δ (fundedPages k (padLabels (snoc labels l) 6) (padLabels tape 7)
      (header (SourceBudget.input k a)).budget (Batch.Mixed.now k policy (SourceBudget.input k a) (Ordinary.bump 4 i)).log table log) := by
  have left := Proof.conjLeft post
  have right := Proof.conjLeft (Proof.conjRight post)
  have ret := Proof.conjRight (Proof.conjRight post)
  have pass := Inputs.previous (Inputs.previous (Proof.conjLeft left))
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have three := triple l step state (Clocked.reached pass) old
  exact move (.conjLeft (.conjRight (.conjRight ret))) (pairPages right (pairPages left three))

def funds (k : Nat) (labels tape N p table log : Term n) :=
  Formula.conj (Credit.funded log)
    (.conj (Refill.reserve k labels tape N p table log)
      (.conj (Left.ReserveCheck.Tape.valid tape) (Check.Cells.valid (Check.packetGuard k) tape)))

def before
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape
      w shelf ctx xs cs)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
    Proof Δ (fundedPages k labels tape (header g).budget src.log table log) := by
  have cur := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft pre))
  have bank := Proof.conjRight safe
  have paid := Proof.conjRight bank
  have links := Proof.conjRight paid
  have tapes := Proof.conjRight links
  exact .conjIntro (.conjLeft (.conjRight (.conjRight cur)))
    (.conjIntro (.conjIntro (.conjLeft bank) (.conjIntro (.conjLeft paid) (.conjLeft links)))
      (.conjIntro (.conjLeft tapes) (.conjLeft (.conjRight tapes))))

def insertFunds
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape
      w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g i
    let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
    let c := bodyArg x
    Proof Δ (funds k (labelsAfter labels w c) (padLabels tape 7) (header g).budget dst.log table
      (finalLog k pol g i log pc w c src)) := by
  have args := Book.enter pre (Book.enable pre en)
  have input := Prepare.enter (Prepare.realize args)
  have paid := Credit.birth pc input (.conjLeft safe)
  have path := Proof.conjLeft paid
  have kept := seven (Support.Check.Origin.label (bodyArg x) (Env.obj w))
    (.conjLeft path) (.conjLeft (.conjRight path)) (before pre safe)
  exact .conjIntro (.conjRight paid) (.conjRight (extend _ (extend _ kept)))

def collectFunds
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape
      w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
    Proof Δ (funds k (padLabels labels 7) (padLabels tape 7) (header g).budget dst.log table
      (logAt k init rest decide a i pc x log w)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let mid := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  have path := Collection.run pre en
  have kept := seven .zero (.conjLeft path) (.conjLeft (.conjRight path)) (before pre safe)
  have paid := Credit.register k (header g).budget pc
    (Support.Check.Origin.colHole (firstArg x) (matrixAt x)) mid (.conjLeft safe)
    (Credit.otherMode (j := 5) (by decide) (Support.Check.savedTag w
      (Ordinary.bump 2 (width k src.board)) (Ordinary.bump 2 (size src.log))
        (pair (firstArg x) (matrixAt x)) 5) _ _)
  exact .conjIntro paid (.conjRight (extend _ kept))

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
