import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectCarry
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
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
def appendRows
    (old : Proof Δ (packedRows k init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (security₀ : let g := SourceBudget.input k a
                 let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
                 Proof Δ (security k (header g).budget src.log src.board labels (snoc log z)))
    (file : let g := SourceBudget.input k a
            let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
            Proof Δ (Journal.filed k scanner a (header g).budget table src.log labels tape
              (snoc log z) (snoc shelf .zero))) :
    Proof Δ (packedRows k init rest decide scanner a i table (snoc log z) labels tape w
      (snoc shelf .zero) ctx xs cs) := by
  have data := Proof.conjLeft old
  have cur := Proof.conjLeft (Proof.conjLeft data)
  have clock := Proof.conjRight cur
  have rows := Proof.conjRight data
  have checks := Proof.conjRight (Proof.conjRight rows)
  have stored := Proof.conjLeft file
  have info := Proof.conjRight file
  have saved := Proof.conjRight stored
  have safe := Proof.conjRight old
  have paid := Proof.conjRight safe
  have bank := Proof.conjRight paid
  have mt := Proof.conjRight bank
  have tapes := Proof.conjRight mt
  have tail := Proof.conjRight tapes
  have current := Proof.conjRight info
  refine .conjIntro (.conjIntro (.conjIntro (.conjIntro (.conjLeft cur)
    (.conjIntro (.conjLeft clock) (.conjIntro (.conjLeft (.conjRight clock)) security₀)))
    (.conjIntro (.conjLeft info) (.conjLeft stored)))
    (.conjIntro ?_ (.conjIntro (.conjLeft saved) (.conjIntro (.conjLeft checks)
      (.conjIntro (.conjRight saved) (.conjRight (.conjRight checks))))))) ?_
  · exact Shelf.rows (.conjLeft rows) (fun hit => Shelf.raiseTree (Vault.longer log z) (Nested.appendLog z hit))
  · exact .conjIntro (.conjRight current) (.conjIntro (.conjLeft paid)
      (.conjIntro (Refill.addLog z (.conjLeft bank)) (.conjIntro (.conjLeft mt)
      (.conjIntro (.conjLeft tapes) (.conjIntro (.conjLeft tail)
      (.conjIntro (.conjLeft current) (.conjRight (.conjRight tail))))))))

def extendRows (d₀ : Callback) (j : Nat)
    (old : Proof Δ (packedRows (j+1) init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (h : let k := j+1
         let g := SourceBudget.input k a
         let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
         Proof Δ (d₀.issued k scanner a (header g).budget table src.log src.board log labels tape shelf x z u l A d w)) :
    let k := j+1
    let N := (header (SourceBudget.input k a)).budget
    let after := d₀.logAt k N x z u A d log w
    Proof Δ (packedRows k init rest decide scanner a i table after labels tape w (snoc shelf .zero) ctx xs cs) := by
  let k := j+1
  let N := (header (SourceBudget.input k a)).budget
  have cur := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old))
  have prior := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have safe := addCallback d₀ N x z u A d w (withinPrev (d₀.price j a)) prior
  exact appendRows old safe (.conjLeft (.conjRight h))

def insertDenial (d₀ : Callback) (j : Nat)
    (old : Proof Δ (packedRows (j+1) init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (h : let k := j+1
         let g := SourceBudget.input k a
         let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
         Proof Δ (d₀.issued k scanner a (header g).budget table src.log src.board log labels tape shelf x z u l A d w)) :
    let k := j+1
    let N := (header (SourceBudget.input k a)).budget
    let after := d₀.logAt k N x z u A d log w
    let item := d₀.itemAt k N x z u l A d log w
    Proof Δ (packedRows k init rest decide scanner a i table after labels tape w (snoc shelf .zero)
      (TreeScan.push (Exit.neg (form d₀.source)) ctx) (TreeScan.push item.value xs) (TreeScan.push item.cert cs)) :=
  augment (extendRows d₀ j old h) (.conjLeft h)

end Collect

end Permit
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
