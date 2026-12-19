import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinAppend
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
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



namespace Journal
open Ledger.Minimum (savedFrame question)
open Service.Least.Initial (memo)

/-- Mode two is distinct from both reservation modes. The credit checks
for modes three and five are consequently vacuous at a fresh trial. -/
def ticket (k : Nat) (A : Aux.F) (N x z u a d log w j xs : Term n) :
    let y := savedFrame j w
    let c := Service.Least.Initial.cert k N x z u a d log y xs (question A) (Minimum.contextAt A j)
    Proof Δ (Refill.allowed k (Cert.pointer c)) := by
  let y := savedFrame j w
  let t := Service.Least.Initial.memo k N x z u a d y xs
  let r := reference log (question A) (Minimum.contextAt A j) .zero .zero
  let v := Nested.record (packet t r (Env.obj y)) u .zero a d N (Grid.indices x) (Grid.indices z)
  have gate := Service.Least.Initial.gateAt (Δ := Δ) A j w log x z x (Birth.roof a N (Grid.indices x))
    (Birth.roof d N (Grid.indices z)) (Prefix.Check.body k u) (Birth.roof a N (Grid.indices x)) xs
  have mode := Service.two (t := t) (r := r) A (.conjRight gate)
  have raw : Proof Δ (.conj (Left.ReserveCheck.atRecord t u) (Check.atRecord k t u)) :=
    .conjIntro
      (.impIntro (.impIntro (.absurd (.impElim (Anchor.distinct 2 3 (by decide))
        ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))
      (.impIntro (.impIntro (.absurd (.impElim (Anchor.distinct 2 5 (by decide))
        ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))
  have h : Proof Δ (Refill.allowed k v) :=
    .conjIntro (Left.ReserveCheck.pack _ _ _ _ _ _ _ (.conjLeft raw))
      (Check.pack _ _ _ _ _ _ _ (.conjRight raw))
  have trees := Refill.negativeAt .zero y (question A) (Service.Least.Initial.token x z y xs) h
  exact .conjIntro
    (.impElim (Left.ReserveCheck.take (Parametric.active (.conjLeft trees))) (headEq _ _))
    (.impElim (Check.take (Parametric.active (.conjRight trees))) (headEq _ _))

def tick (A : Aux.F)
    (rows : Proof Δ (Shelf.valid k N table (Series.Dynamic.pagesAt k N p b i)
      (Service.Least.Initial.pivotAt k N p b i) log (size log) (Minimum.frame w i)
      (Minimum.contextAt A i) xs cs))
    (old : Proof Δ (Vault.checked k labels tape s (Minimum.frame w i) (Minimum.contextAt A i) xs cs)) :
    let j := Term.unary .succ i
    Proof Δ (Vault.checked k L H t (Minimum.frame w j) (Minimum.contextAt A j)
      (Travel.snoc xs (Service.Least.Initial.nextValue k N p b w i xs))
      (Service.Least.Initial.nextTrees k A N p b log w i xs cs)) :=
  advance A _ _ rows old (ticket k A N _ _ _ _ _ log w i xs)

end Journal
end LeastLeaf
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
