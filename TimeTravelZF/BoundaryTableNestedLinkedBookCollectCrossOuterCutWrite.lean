import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterCutRoof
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
namespace Cut
def leftLive (k : Nat) (N pc w xs : Term n) (src : Row n)
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx))) :
    Proof Δ (nonzeroTerm (Annotation.left (Cutting.memo k N pc l w xs src))) := by
  let t := Cutting.memo k N pc l w xs src
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  have eq := Annotation.head frame
  exact .impIntro (.impElim (PRA.under _ (Cert.Vault.Special.checked proof))
    ((PRA.under _ eq.symmEq).eqTrans assumeEq))

def admissible (k : Nat) (N pc log w xs : Term n) (src : Row n)
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx))) :
    Proof Δ (Refill.allowed k (Cutting.ptr k N pc f l log w xs ctx src)) := by
  have nz := leftLive k N pc w xs src proof
  let z := Cutting.ptr k N pc f l log w xs ctx src
  have eq := Annotation.head (Annotation.head (Proof.refl (Δ := Δ) z))
  have p := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq)))
  have b := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode p)))
  have good := mapOne .leftCode b
  have safe : Proof Δ (nonzeroTerm (Annotation.left (note z))) :=
    .impIntro (.impElim (PRA.under _ nz) ((PRA.under _ good.symmEq).eqTrans assumeEq))
  exact .conjIntro (.impIntro (.absurd (.impElim (PRA.under _ safe) assumeEq)))
    (.impIntro (.absurd (.impElim (PRA.under _ safe) assumeEq)))

def save (pc : Term n)
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx)))
    (move : Proof Δ (Batch.Mixed.pairResult k policy (SourceBudget.input k a) i))
    (ready : Proof Δ (Records.ready k init emit decide scanner a i table log shelf labels))
    (pol : policy = strategy k init emit decide)
    (book : Proof Δ (Book.holds k labels (Batch.Mixed.now k policy (SourceBudget.input k a) i).log log shelf))
    (tracking : let g := SourceBudget.input k a
                let src := Batch.Mixed.now k policy g i
                Proof Δ (Unary.tracking k (header g).budget table src.log src.board log (size log) labels w ctx xs cs))
    (safe : Proof Δ (Branch.guards k policy a i table log labels tape w shelf ctx xs cs)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let N := (header g).budget
    let next := Cutting.extended k N pc f l log w xs ctx src
    let val := Cutting.value k N pc l w xs src
    let cert := Cutting.cert k N pc f l log w xs ctx src
    Proof Δ (Branch.guards k policy a (.unary .succ i) table next (padLabels labels 2)
      (padLabels tape 2) w (Travel.snoc shelf cs) (TreeScan.push (Exit.neg f) ctx)
      (TreeScan.push val xs) (TreeScan.push cert cs)) := by
  subst policy
  let pol := strategy k init emit decide
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let N := (header g).budget
  let t := Cutting.memo k N pc l w xs src
  let z := Cutting.ptr k N pc f l log w xs ctx src
  let val := Cutting.value k N pc l w xs src
  let slot := reference log f ctx .zero .zero
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight tracking))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight move))
  have bank := Proof.conjRight safe
  have data := Proof.conjRight bank
  have mt := Proof.conjRight data
  have tapes := Proof.conjRight mt
  have cells := Proof.conjRight (Proof.conjRight tapes)
  have res := Refill.pairReserve (Links.target t slot) pages (.conjLeft tracking)
    (.conjLeft (.conjRight tracking)) len (show Proof Δ (Refill.reserve k labels tape N src.log table log) from
      .conjIntro (.conjLeft bank) (.conjIntro (.conjLeft data) (.conjLeft mt)))
  have left := Left.ReserveCheck.Tape.blank (Left.ReserveCheck.Tape.blank (Proof.conjLeft tapes))
  have right := Check.Cells.blank (Check.Cells.blank (Proof.conjLeft (Proof.conjRight tapes)))
  have nz := leftLive k N pc w xs src proof
  have funds := Credit.add (t := t) (Proof.conjLeft safe)
    (.impIntro (.absurd (.impElim (PRA.under _ nz) assumeEq))) slot
  have rows := Refill.bothPages move tracking (Proof.conjRight cells)
  have neg := Refill.negativeAt (snapshot k dst.log dst.board) w f val (admissible k N pc log w xs src proof)
  have store := Proof.conjRight (Proof.conjRight ready)
  refine .conjIntro funds (.conjIntro (.conjLeft res) (.conjIntro (.conjLeft (.conjRight res))
    (.conjIntro (.conjRight (.conjRight res)) (.conjIntro left (.conjIntro right
      (.conjIntro (Refill.archive (src := src) (dst := dst) pc f l pages (.conjLeft store) ?_ (.conjLeft rows))
        (Vault.includeHead (.conjRight rows) (Refill.inert _ _ _ _ _ _ _ _) (.conjLeft neg) (.conjRight neg))))))))
  refine Vault.grow ?_ (Vault.twice _ _ _) len (.conjRight (.conjLeft tracking)) store book
    (Vault.twice _ _ _) (extendBound (Vault.longer _ _) (Vault.longer _ _)) (.conjLeft cells)
  intro A j x hit
  exact Book.pairSlot (PRA.under A move) hit
end Cut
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
