import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPair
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
open Aux.Boundary (rawQ)
open Aux.Replay (sourceGrade)

inductive Callback
  | graph
  | counter

def Callback.source : Callback → Aux.F
  | .graph => .ex (.neg (rawQ 1 2 0))
  | .counter => counterBody

def Callback.index : Callback → Nat
  | .graph => 7
  | .counter => 8

def Callback.guard (d₀ : Callback) (k : Nat) (N u y : Term n) :=
  match d₀ with
  | .graph => domain k u y
  | .counter => reserve k N u y

theorem Callback.large (d₀ : Callback) : 5 < d₀.index+1 := by cases d₀ <;> decide
theorem Callback.cost (d₀ : Callback) : sourceGrade d₀.source + 1 ≤ 34 := by cases d₀ <;> decide
theorem Callback.room (d₀ : Callback) : d₀.source.obj ≤ (match d₀ with | .graph => 2 | .counter => 4) :=
  by cases d₀ <;> decide

def Callback.price (d₀ : Callback) (j : Nat) (a : Term n) :
    Proof Δ (Internal.lower (header (SourceBudget.input (j+1) a)).budget
      (.unary .succ (required (form d₀.source)))) := by
  have boot := SourceBudget.startFunds (Δ := Δ) (j+1) (.zero 3) a
  have cut := Proof.conjLeft (SourceBudget.towerBounds j a (Proof.conjRight boot))
  have lower := Proof.conjLeft (quoteRank (Δ := Δ) (Theory.Compile.assumption j))
  have upper := Proof.conjRight (quoteRank (Δ := Δ) d₀.source)
  have room := Raise.numeralLe (Δ := Δ) (n := n) _ _ (Nat.le_trans d₀.cost (assumptionFloor j))
  exact extendBound cut (incBound (extendBound lower (extendBound room (incBound upper))))

def Callback.fit (d₀ : Callback) (h : Proof Δ (d₀.guard k N u y)) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj (field (d₀.index+1) y))) (form d₀.source)) := by
  have len := mapOne Lists.size (Proof.conjLeft (fieldEq (Δ := Δ) (d₀.index+1) y))
  apply WidthScan.Compiler.quotedForm d₀.source d₀.room
  apply replaceBound len (.refl _)
  cases d₀ <;> exact .conjLeft (.conjRight h)

def Callback.record (d₀ : Callback) (h : Proof Δ (d₀.guard k N u y))
    (live : Proof Δ (Env.live (width k u) (Env.obj y)))
    (tag : Proof Δ (.eq (Service.mode t) (.numeral (d₀.index+1))))
    (e : Proof Δ (.eq (Annotation.frame t) (field (d₀.index+1) y))) :
    Proof Δ (check k N u (Annotation.left t) (Annotation.frame t)) := by
  have obj := (mapOne .leftCode (mapOne bindings e)).eqTrans
    (Proof.conjLeft (fieldEq (d₀.index+1) y)).symmEq
  have active := replaceBound (.refl _) (mapOne .succ (Env.peakMap obj).symmEq) live
  have no : ∀ v : Nat, d₀.index+1 ≠ v → Proof Δ (Formula.eq (Service.mode t) (.numeral v)).neg := by
    intro v ne
    exact .impIntro (.impElim (Anchor.distinct _ _ ne) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  have no₇ := no 7 (by cases d₀ <;> decide)
  apply Proof.impIntro
  refine .conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (PRA.under _ no₇)) assumeEq))) ?_
  cases d₀ with
  | graph =>
    have no₉ := no 9 (by decide)
    exact .conjIntro (.impIntro (PRA.under _ (PRA.under _ (.conjIntro (changeDomain obj h) active))))
      (.impIntro (.absurd (.impElim (PRA.under _ (PRA.under _ no₉)) assumeEq)))
  | counter =>
    have no₈ := no 8 (by decide)
    exact .conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (PRA.under _ no₈)) assumeEq)))
      (.impIntro (PRA.under _ (PRA.under _ (changeReserve obj h))))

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
