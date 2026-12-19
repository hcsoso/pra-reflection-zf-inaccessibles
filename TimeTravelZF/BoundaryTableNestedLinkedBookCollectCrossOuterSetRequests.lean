import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetResolve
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

namespace Coverage
open Service.Least.Drawing.Route
open Aux (Der Tree Ctx)
open Aux.Boundary
local notation "Req" => Aux.F × Aux.Num

/-- Record requests in the order used by logical lowering. The two
branches of a negative conjunction are visited in reverse order. -/
def requests : Tree → List Req
  | .least A t => [(A,t)]
  | .cut _ l r => requests l ++ requests r
  | .split _ _ l r => requests r ++ requests l
  | .keep _ l | .unpack _ _ l | .doubleNeg _ l | .witness _ l
  | .instanceAt _ _ l | .witnessN _ l | .instanceN _ _ l => requests l
  | _ => []

theorem lowered (t : Tree) (g : Ctx) :
    Unified.sites (Aux.Replay.lower t g) = requests t := by
  induction t generalizing g <;> simp [Aux.Replay.lower,Unified.sites,requests, *]

theorem projected (t : Tree) :
    Ledger.Minimum.Gate.bodies t = (Unified.sites t).map Prod.fst := by
  induction t <;> simp [Ledger.Minimum.Gate.bodies,Unified.sites, *]

theorem requestsAllowed (t : Tree) (h : Aux.Allowed t) :
    ∀ r ∈ requests t, r.1 = Aux.Rows.failure (.var 0) ∧ (r.2 = .var 0 ∨ r.2 = .var 1) := by
  induction t <;> simp only [Aux.Allowed] at h <;> simp [requests] <;> grind

theorem towerCovered (k : Nat) : LeastLeaf.TowerCovered k := by
  intro op o m g path h
  have mem : (op.predicate,op.term) ∈ Unified.sites (Theory.Compile.TowerReplay.start k.pred).tree := Unified.included h
    (by change _ ∈ Unified.sites (.least op.predicate op.term); simp [Unified.sites])
  change _ ∈ Unified.sites (Aux.Replay.lower (Theory.Compile.manuscript k.pred).erase (Theory.Compile.pages k.pred)) at mem
  rw [lowered] at mem
  obtain ⟨hp,ht⟩ := requestsAllowed _ (Theory.Compile.manuscriptAllowed k.pred) _ mem
  change op.predicate = _ at hp
  change op.term = _ ∨ op.term = _ at ht
  unfold LeastLeaf.listed
  rw [hp]
  refine ⟨?_,List.mem_cons_self⟩
  rcases ht with e | e
  · rw [e]
    exact List.mem_cons_self
  · rw [e]
    exact List.mem_cons_of_mem _ List.mem_cons_self

end Coverage

def legalAt
    (old : Proof Δ (atBranch k init (tickets (LeastLeaf.chain k (.zero 3)))
      (replies (machine k init)) (rules k.pred) a table t)) (j : Term n) :
    Proof Δ (Answer.Queue.legal k init (tickets (LeastLeaf.chain k (.zero 3)))
      (replies (machine k init)) a j) :=
  prefixAt (Coverage.towerCovered k) old j

def replayInPRA (k : Nat) (init : Program 1) :
    Proof (n := 0) [] (.all (.all (.all (.all
      (law (machine k init) (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  prefixInPRA k init (Coverage.towerCovered k)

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
