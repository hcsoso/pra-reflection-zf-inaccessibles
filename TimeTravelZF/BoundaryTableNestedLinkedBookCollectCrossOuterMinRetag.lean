import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinResume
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



open Service.Least.Initial (replaceCode replaceValid retag)
open Ledger.Minimum (sizeContext entrySlot)
namespace Journal
variable {op : Program 2} {param : Term n}

/-- The minimum journal holds denials only. Each position can therefore
be rebuilt from the archived pointer, even when the snapshot changes. -/
def atSlot (Y : Term n)
    (emit : ∀ {Ξ : List (Formula n)} {f x c : Term n},
      Proof Ξ (Lower.safeTree k L H t Y f x c) → Proof Ξ (Inputs.row op param f x c))
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs))
    (slot : Proof Δ (Travel.slot ctx i (Exit.neg f))) :
    Proof Δ (Inputs.row op param (Env.get ctx i) (Env.get xs i)
      (.binary replaceCode (Env.get cs i) Y)) := by
  have entry := Parametric.Checked.take (Inputs.change (Inputs.value slot) (.refl _) (.refl _)
    (Inputs.atRow rows (Grid.inside slot)))
  have prior := Refill.prior old slot
  exact Inputs.change (Inputs.value slot).symmEq (.refl _) (replaceValid Y entry).symmEq
    (emit (Lower.deny t Y f (Env.get xs i) prior))

def retagAll (A : Aux.F) (u : Term n)
    (emit : ∀ {Ξ : List (Formula n)} {f x c : Term n},
      Proof Ξ (Lower.safeTree k L H t (Minimum.frame w u) f x c) →
        Proof Ξ (Inputs.row op param f x c))
    (rows : Proof Δ (Shelf.valid k N table p b log bound (Minimum.frame w j)
      (Minimum.contextAt A j) xs cs))
    (old : Proof Δ (Vault.checked k labels tape s (Minimum.frame w j)
      (Minimum.contextAt A j) xs cs)) :
    Proof Δ (Inputs.aligned op param (Minimum.contextAt A j) xs (Service.Least.Initial.retag cs w u)) := by
  have len := Proof.conjLeft (Proof.conjRight rows)
  have sz := Proof.conjRight ((Anchor.sizeLaw replaceCode).prove (Δ := Δ)
    (Anchor.sizeRules _) cs .zero (Minimum.frame w u))
  refine Inputs.build (.conjLeft rows) (sz.eqTrans len) (.impIntro ?_)
  let ctx := Minimum.contextAt A j
  let i := Inputs.witness (Inputs.inspect op) (size ctx) (Inputs.bundle param ctx xs (Service.Least.Initial.retag cs w u))
  let Φ := Inputs.inRange ctx i
  have h : Proof (Φ :: Δ) Φ := assumeEq
  have slot := Inputs.available (replaceBound (PRA.under Φ len.symmEq) (.refl _) h)
  have tree := Inputs.value (mappedSlot replaceCode (Minimum.frame w u) slot)
  refine Inputs.change (.refl _) (.refl _) tree.symmEq ?_
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Φ :: Δ) (.eq i .zero) := assumeEq
    have first : Proof (.eq i .zero :: Φ :: Δ) (Travel.slot ctx i (Minimum.receiver A)) :=
      (mapTwo Lists.lookup (.refl ctx) e).eqTrans (lookupFirst _ _)
    exact atSlot _ emit (PRA.under _ (PRA.under Φ rows)) (PRA.under _ (PRA.under Φ old)) first
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Φ :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    have le := replaceBound (sizeContext A j) (mapOne .succ e) (PRA.under _ h)
    have lt := replaceBound (predSucc j) (.refl _) (Travel.Birth.predLower le)
    have later := (mapTwo Lists.lookup (.refl ctx) e).eqTrans (entrySlot A lt)
    exact atSlot _ emit (PRA.under _ (PRA.under Φ rows)) (PRA.under _ (PRA.under Φ old)) later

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
