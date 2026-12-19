import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnExecute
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
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


def slotsFor {o : Nat} (r : Term n)
    (links : ∀ i < o, Proof Δ (Travel.Agreement.agrees s
      (Env.get x (.numeral i)) (Env.get y (.numeral i)))) :
    Depth.Slots Δ r (ObjectWalk.world r s x y) o :=
  ⟨replaceBound (pairFields.left _ _).symmEq (.refl _) (withinSelf _),
    fun i hi => (ObjectWalk.start s r x y).give (ObjectWalk.fromZero (links i hi))⟩

def compareRows {o : Nat} (A₀ : Aux.F) (fit : A₀.obj ≤ o)
    (cap : Proof Δ (Internal.lower (size h) (.numeral o)))
    (rows : Proof Δ (Rows.done s h x y)) :
    Proof Δ (ObjectWalk.Joint.valid (form A₀) (form A₀) s x y) := by
  have pos (j : Nat) (lt : j < o) : Proof Δ (Inputs.inRange h (.numeral j)) :=
    extendBound cap (Raise.numeralLe (j+1) o lt)
  refine .conjIntro (Depth.walk (slotsFor _ (fun i hi => Rows.recovered rows (pos i hi)))
    A₀ fit (withinSelf _)) (Depth.walk (slotsFor _ ?_) A₀ fit (withinSelf _))
  intro j hj
  have l := ObjectWalk.Joint.marked (replaceBound (Proof.conjLeft rows).symmEq (.refl _) (pos j hj))
  have r := ObjectWalk.Joint.marked (replaceBound
    (Proof.conjLeft (Proof.conjRight rows)).symmEq (.refl _) (pos j hj))
  exact Occurrence.transport l.symmEq r.symmEq ObjectWalk.Joint.probeOne

/-- The graph reads y, x and the relation parameter. The intervening
roof slot is deliberately absent from the range of this renaming. -/
def graphSlots : Nat → Nat
  | 0 => 1
  | 1 => 0
  | _+2 => 3

def changeRoof (src dst : Term n)
    (left : Proof Δ (.eq (Env.obj src) (TreeScan.push y (TreeScan.push x (TreeScan.push r h)))))
    (right : Proof Δ (.eq (Env.obj dst) (TreeScan.push y (TreeScan.push x (TreeScan.push q h)))))
    (tail : Proof Δ (Inputs.inRange h .zero)) :
    ProofTree.ObjectLift.Bindings Δ graphSlots graphSlots src dst := by
  constructor
  · intro i
    have l := Env.readMap left (.numeral (graphSlots i))
    have d := Env.readMap right (.numeral (graphSlots i))
    refine l.eqTrans (Proof.eqTrans ?_ d.symmEq)
    match i with
    | 0 =>
      exact ((Env.next _ _ .zero).eqTrans (Env.first _ _)).eqTrans
        ((Env.next _ _ .zero).eqTrans (Env.first _ _)).symmEq
    | 1 => exact (Env.first _ _).eqTrans (Env.first _ _).symmEq
    | _+2 =>
      exact ((Env.next _ _ (.numeral 2)).eqTrans ((Env.next _ _ .one).eqTrans
        (Env.next _ _ .zero))).eqTrans ((Env.next _ _ (.numeral 2)).eqTrans
          ((Env.next _ _ .one).eqTrans (Env.next _ _ .zero))).symmEq
  · intro i
    have len (a b : Term n) (eq : Proof Δ (.eq (Env.obj a)
        (TreeScan.push y (TreeScan.push x (TreeScan.push b h))))) :
        Proof Δ (Inputs.inRange (Env.obj a) (.numeral (graphSlots i))) := by
      have e := (mapOne Lists.size eq).eqTrans ((sizeCons _ _).eqTrans
        (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ (sizeCons _ _)))))
      have lt : graphSlots i < 4 := by
        cases i with
        | zero => decide
        | succ i => cases i <;> simp [graphSlots]
      exact replaceBound e.symmEq (.refl _) (extendBound (incBound (incBound (incBound tail)))
        (Raise.numeralLe _ 4 lt))
    exact (ObjectWalk.Joint.marked (len _ _ left)).eqTrans
      (ObjectWalk.Joint.marked (len _ _ right)).symmEq

def moveGraph
    (binding : ProofTree.ObjectLift.Bindings Δ graphSlots graphSlots w v)
    (check : Proof Δ (ObjectWalk.Joint.valid f (form (graph 1 0 3)) s m (Env.obj w))) :
    Proof Δ (ObjectWalk.Joint.valid f (form (graph 1 0 3)) s m (Env.obj v)) := by
  have step := ProofTree.ObjectLift.both (s := s) (m := m) (f := f) (graph 0 1 2) binding
  rw [Aux.Boundary.renameGraph] at step
  exact step check

end CounterReturn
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
