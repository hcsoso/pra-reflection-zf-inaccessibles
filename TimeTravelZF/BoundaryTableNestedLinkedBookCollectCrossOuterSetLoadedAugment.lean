import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedReplaceRows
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

def augment
    (old : Proof Δ (packedRows k init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (h : let g := SourceBudget.input k a
         let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
         Proof Δ (Loaded.valid k (header g).budget table src.log src.board log labels tape w f x c)) :
    Proof Δ (packedRows k init rest decide scanner a i table log labels tape w shelf
      (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) := by
  have rows := Proof.conjRight (Proof.conjLeft old)
  have book := Proof.conjRight rows
  have data := Proof.conjRight book
  have tail := Proof.conjLeft data
  have arith := Proof.conjRight data
  have guards := Proof.conjLeft (Proof.conjRight h)
  have tests := Proof.conjRight (Proof.conjRight h)
  have paid := Proof.conjRight (Proof.conjRight old)
  have saved := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight paid)))
  have cells := Proof.conjRight (Proof.conjRight saved)
  refine .conjIntro (.conjIntro (.conjLeft (.conjLeft old))
    (.conjIntro (Shelf.insert (.conjLeft rows) (.conjLeft h))
    (.conjIntro (.conjLeft book) (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft tail) (.conjLeft (.conjLeft guards)))
      (TreeCheck.add (.conjRight tail) (.conjRight (.conjLeft guards))))
    (.conjIntro (.conjLeft arith) (Deep.add (.conjRight arith) (.conjRight guards))))))) ?_
  exact replaceRows old (.refl _) (Vault.includeHead cells (.conjLeft tests)
    (.conjLeft (.conjRight tests)) (.conjRight (.conjRight tests)))

variable {args vals certs origin : Term n} {fallback : Program 3}

def secured (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  Formula.conj (waitingFor .roofs k init (issueCode k rest) fallback scanner a i table log labels w shelf args vals certs f origin)
    (Branch.guards k (Block.policyAt k init (roofDriver k rest) (Service.update k fallback))
      a i table log labels tape w shelf args vals certs)

def nextRows (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k fallback)
  let j := Term.unary .succ i
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame (note (selectedKey args certs f)) x
  let y := width k (Batch.Mixed.now k pol g j).board
  packedRows k init (roofDriver k rest) (Service.update k fallback) scanner a (.unary .succ j)
    table log (padLabels labels 1) (padLabels tape 1) v shelf nextCtx (nextVals v y x) (nextCerts v y c)

def preserveRows
    (h : Proof Δ (secured k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (nextRows k init rest fallback scanner a i table log labels tape shelf args certs f) := by
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k fallback)
  let t := note (selectedKey args certs f)
  let r := refAt (fst (selectedKey args certs f))
  have done := twoMoves (Proof.conjLeft h)
  have act := Proof.conjLeft done
  have ret := Proof.conjLeft act
  have call := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have details := Proof.conjRight act
  have row := Proof.conjLeft details
  have shape := Proof.conjRight details
  have cmd := issueFromQueue k init rest (Service.update k fallback)
    j g (Batch.Mixed.reg k pol g j) args certs f log shelf origin r call (.conjLeft shape)
  have one := restoreOne (vals := vals) (tape := tape) (.conjIntro (.conjLeft (.conjLeft h)) (.conjRight h)) act
  have moved := carry one (slot row) cmd (.conjLeft (.conjRight shape))
  have out := Proof.conjLeft (Proof.conjRight done)
  have saved := liveSlot (ProofTree.Context.branchEnv (counter t) (Annotation.frame t)) row
  exact augment (.conjRight moved) (certify (locate out) (.conjRight saved))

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
