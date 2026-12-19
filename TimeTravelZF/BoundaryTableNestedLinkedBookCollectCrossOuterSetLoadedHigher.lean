import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedBetween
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

open TreeScan.ClosedUse (form)
open Aux.Boundary (higher)
open Service.Least (two)
open ProofTree.Context (branchEnv)

def singleRow (k : Nat) (N table p b log labels w f x c : Term n) :=
  Synthesis.ready k N table p b log (size log) w
    (TreeScan.push f .zero) (TreeScan.push x .zero) (TreeScan.push c .zero) labels

def oneProof (h : Proof Δ (SetReply.certified k N table p b log labels w f x c)) :
    Proof Δ (singleRow k N table p b log labels w f x c) := by
  have guards := Proof.conjRight h
  exact .conjIntro (Shelf.insert (Shelf.empty _ _ _ _ _ _ _ _) (.conjLeft h))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (Ledger.Physical.empty _) (.conjLeft (.conjLeft guards)))
      (TreeCheck.add (TreeCheck.empty _ _) (.conjRight (.conjLeft guards))))
    (Deep.add Deep.empty (.conjRight guards)))

def carryOne (step : Proof Δ (Batch.Mixed.localRoofResult k policy (SourceBudget.input k a) i q))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k a) i).log)))
    (pre : let g := SourceBudget.input k a
           let src := Batch.Mixed.now k policy g i
           Proof Δ (singleRow k (header g).budget table src.log src.board log labels w f x c)) :
    let g := SourceBudget.input k a
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (singleRow k (header g).budget table dst.log dst.board log (padLabels labels 1) w f x c) := by
  have next := carryShelf step len (.conjLeft pre) (.conjLeft (.conjRight pre))
  exact .conjIntro (.conjLeft next) (.conjIntro (.conjRight next) (.conjRight (.conjRight pre)))

def combine {A₀ : Aux.F} {r₀ : Item n}
    (positive : Proof Δ (ok k N table p b log labels tape w A₀ r₀))
    (negative : Proof Δ (singleRow k N table p b log labels w (Exit.neg (form A₀)) x c)) :
    Proof Δ (Synthesis.ready k N table p b log (size log) w
      (Service.Least.two (form A₀) (Exit.neg (form A₀))) (Service.Least.two r₀.value x) (Service.Least.two r₀.cert c) labels) := by
  have guards := Proof.conjLeft (Proof.conjRight positive)
  have data := Proof.conjRight negative
  have board := Proof.conjLeft data
  exact .conjIntro (Shelf.insert (.conjLeft negative) (.conjLeft positive))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft board) (.conjLeft (.conjLeft guards)))
      (TreeCheck.add (.conjRight board) (.conjRight (.conjLeft guards))))
    (Deep.add (.conjRight data) (.conjRight guards)))

def goalAt : Term n := form (higher 0 1)

def receiverFrame (t x : Term n) := Env.extended false (ProofTree.Context.resume t) (lhs x)

def reply (k : Nat) (N table p b log labels t x c y : Term n) :=
  let v := receiverFrame t x
  let yes := proofOfRoof v y
  Synthesis.ready k N table p b log (size log) v (Service.Least.two goalAt (Exit.neg goalAt))
    (Service.Least.two yes.value (rhs (rhs x))) (Service.Least.two yes.cert (rhs (lhs c))) labels

def assemble (row : Proof Δ (boundary k t r))
    (out : Proof Δ (effect k policy a i (lhs x) t))
    (len : Proof Δ (.eq (size labels) (size (Batch.Mixed.now k policy (SourceBudget.input k a) i).log)))
    (incoming : let g := SourceBudget.input k a
                let src := Batch.Mixed.now k policy g i
                Proof Δ (challenge .roofs k (header g).budget table src.log src.board log labels t x c)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (reply k (header g).budget table dst.log dst.board log (padLabels labels 1) t x c
      (width k src.board)) := by
  have saved := liveSlot (branchEnv (counter t) (Annotation.frame t)) row
  have neg := carryOne (.conjLeft out) len (oneProof (.conjRight (.conjRight incoming)))
  exact combine (tape := .zero) (certify (locate out) (.conjRight saved)) neg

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
