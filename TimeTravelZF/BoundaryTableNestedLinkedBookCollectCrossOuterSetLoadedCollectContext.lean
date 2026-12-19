import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectOrdinary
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

namespace GraphReply
open TreeScan.ClosedUse (form)
variable {args vals certs origin : Term n} {fallback : Program 3}

def goal : Term n := Exit.neg question
def context : Term n := Service.Least.two goal (Exit.neg goal)
def journal (k : Nat) (N log w : Term n) (src : Row n) :=
  let b := debit src.board
  let u := firstPage k N src
  Callback.graph.logAt k N (width k b) (width k u) u (size src.log) (size (savedPage src.log b)) log w
def item (k : Nat) (N log w : Term n) (src : Row n) :=
  let b := debit src.board
  let u := firstPage k N src
  Callback.graph.itemAt k N (width k b) (width k u) u .zero (size src.log) (size (savedPage src.log b)) log w
def valuesAt (k : Nat) (N log w x : Term n) (src : Row n) :=
  Service.Least.two (item k N log w src).value (rhs (rhs x))
def certsAt (k : Nat) (N log w c : Term n) (src : Row n) :=
  Service.Least.two (item k N log w src).cert (rhs (lhs c))

def guarded (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let run := roofDriver k rest
  let back := Service.update k fallback
  let pol := Block.policyAt k init run back
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let src := Batch.Mixed.now k pol g j
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := frameAt k N args certs f
  let L := journal k N log v src
  let cs := certsAt k N log v c src
  Formula.conj (packedRows k init run back scanner a m table L (padLabels labels 2)
      (padLabels tape 2) v (snoc shelf .zero) context (valuesAt k N log v x src) cs)
    (.conj (pagesAt k init (issueCode k rest) fallback a m L)
      (nonzeroTerm (Annotation.left (note (selectedKey context cs goal)))))

def protect (j : Nat)
    (h : Proof Δ (graphBirth (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin)) :
    Proof Δ (guarded (j+1) init rest fallback scanner a i table log labels tape shelf args certs f) := by
  let k := j+1
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (roofDriver k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let r := refAt (fst (selectedKey args certs f))
  have received₀ := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft h))
  have act := Proof.conjLeft received₀
  have ret := Proof.conjLeft act
  have rows := Proof.conjRight received₀
  have call := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have shape := Proof.conjRight (Proof.conjRight act)
  have cmd := issuePairFromQueue k init rest (Service.update k fallback)
    m g (Batch.Mixed.reg k pol g m) args certs f log shelf origin r call (.conjLeft shape)
  have done := Proof.conjRight h
  have issued := Proof.conjRight done
  have old := pairRows rows cmd (Proof.conjLeft done)
  have grown := extendRows .graph j old issued
  have yes := Loaded.rename (Higher.tag 8 Higher.graphShape) (Proof.conjLeft issued)
  have out := augment grown yes
  have data := Proof.conjLeft out
  have cur := Proof.conjLeft (Proof.conjLeft data)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have deny : Proof Δ (mem context (Exit.neg goal)) := memTail _ (memHead _ _)
  exact .conjIntro out (.conjIntro (.conjRight (.conjRight issued))
    (Denied.ordinary (.conjLeft (.conjRight data)) safe deny))

end GraphReply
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
