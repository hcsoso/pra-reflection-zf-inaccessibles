import TimeTravelZF.BoundaryTIProvenanceRestartInvoke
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

open Aux.Replay (sourceGrade)
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded (Model)
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed (input tower)

def requestPrice (M : Model) {n : Nat} {Δ : List (Formula n)} (r : Request) (j : Nat) (a : Term n) :
    Proof Δ (Internal.lower (header (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.input M (j+1) a)).budget
      (.unary .succ (required (form r.body)))) := by
  have cut := extendBound (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.tower M (Δ := Δ) j a)
    (withinNext (withinSelf _))
  have lower := Proof.conjLeft (quoteRank (Δ := Δ) (Theory.Compile.assumption j))
  have upper := Proof.conjRight (quoteRank (Δ := Δ) r.body)
  have room := Raise.numeralLe (Δ := Δ) (n := n) _ _ (Nat.le_trans r.cost (assumptionFloor j))
  exact extendBound cut (incBound (extendBound lower (extendBound room (incBound upper))))

def callbackPrice (M : Model) {n : Nat} {Δ : List (Formula n)} (d₀ : Callback) (j : Nat) (a : Term n) :
    Proof Δ (Internal.lower (header (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.input M (j+1) a)).budget
      (.unary .succ (required (form d₀.source)))) := by
  have cut := extendBound (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.tower M (Δ := Δ) j a)
    (withinNext (withinSelf _))
  have lower := Proof.conjLeft (quoteRank (Δ := Δ) (Theory.Compile.assumption j))
  have upper := Proof.conjRight (quoteRank (Δ := Δ) d₀.source)
  have room := Raise.numeralLe (Δ := Δ) (n := n) _ _ (Nat.le_trans d₀.cost (assumptionFloor j))
  exact extendBound cut (incBound (extendBound lower (extendBound room (incBound upper))))

namespace CounterReturn

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


open Path.Retain
open Answer.PreserveRows (denialAtAny place)
open Aux.Replay (sourceGrade)


def counterPrice (M : Model) {n : Nat} {Δ : List (Formula n)} (j : Nat) (a p b w : Term n) :
    let N := (header (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.input M (j+1) a)).budget
    Proof Δ (Internal.lower (Merge.cap (travelData (j+1) N p b w)) (required negative)) := by
  let N := (header (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.input M (j+1) a)).budget
  let A₀ := Aux.F.neg (rawAnswer 0 1 2)
  have cut := extendBound (TimeTravelZF.Inaccessible.Induction.Transfer.Funded.Packed.tower M (Δ := Δ) j a)
    (withinNext (withinSelf _))
  have lower := Proof.conjLeft (quoteRank (Δ := Δ) (Theory.Compile.assumption j))
  have upper := Proof.conjRight (quoteRank (Δ := Δ) A₀)
  have room := Raise.numeralLe (Δ := Δ) (n := n) (sourceGrade A₀ + 1) _
    (Nat.le_trans (show sourceGrade A₀ + 1 ≤ 34 by decide) (assumptionFloor j))
  have need : Proof Δ (Internal.lower N (.unary .succ (required (form A₀)))) :=
    extendBound cut (incBound (extendBound lower (extendBound room (incBound upper))))
  have cap : Proof Δ (.eq (Merge.cap (travelData (j+1) N p b w)) (.unary .pred N)) :=
    mapOne .pred ((mapOne Machine.Trip.credit (pairFields.left _ _)).eqTrans (Reserve.amount _ _ _ _))
  have e := negEq (Δ := Δ) (rawAnswer 0 1 2)
  exact replaceBound cap.symmEq (mapOne .succ (mapOne _ e)) (prevAllowance need)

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
