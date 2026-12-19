import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectFuel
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

open Journal
open TreeScan.ClosedUse (form)
open Travel.Funding (depth demand)

def fourAtRoot (k : Nat) (a : Term n) :
    Proof Δ (Internal.lower (Frame.fuel (priorBoard k (SourceBudget.input k a))) (.numeral 4)) := by
  let g := SourceBudget.input k a
  let h := header g
  let x := SourceBudget.tree k a
  have saved := batchControl (Δ := Δ) k h.budget h.archive h.base h.height 3
  have base : Proof Δ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  have paid := (readRoot (Δ := Δ) k (.unary (SourceBudget.fuel k) a) a).fuel.eqTrans
    (SourceBudget.fuelEq k a)
  have lower := Ordinary.initial (Δ := Δ) (Travel.Funding.depth x) (Travel.Funding.demand x)
  have margin := Ordinary.liftBy 3 (fitOfGap (Δ := Δ) (zeroAdd (Ordinary.bump 2 (Ordinary.need (Travel.Funding.depth x)))))
  have full := replaceBound paid.symmEq (.refl _) (extendBound lower margin)
  exact replaceBound (leftField (saved.eqTrans base)).symmEq (.refl _) (incBound full)

def firstModes {m₀ : Nat} (le : m₀+1 ≤ 7)
    (live : Proof Δ (Env.live (width k u) (Env.obj (Annotation.frame t))))
    (mode : Proof Δ (.eq (Service.mode t) (.numeral (m₀+1))))
    (fuel : Proof Δ (Internal.lower (Frame.fuel u) (.numeral 4))) :
    Proof Δ (check k N u (Annotation.left t) (Annotation.frame t)) := by
  apply Proof.impIntro
  exact .conjIntro (.impIntro (PRA.under _ (PRA.under _ (.conjIntro fuel live))))
    (.conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct (m₀+1) 8 (by omega))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq))))
    (.impIntro (.absurd (.impElim (Anchor.distinct (m₀+1) 9 (by omega))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))

def initialEntry (q : Request) (x z y : Term n)
    (live : Proof Δ (Env.live x (Env.obj (field (q.index+1) y))))
    (len : Proof Δ (.eq (width k u) (.unary .succ x)))
    (slot₀ : Proof Δ (Travel.slot p d u))
    (clock : Proof Δ (.eq d (.unary .succ A)))
    (fuel : Proof Δ (Internal.lower (Frame.fuel u) (.numeral 4)))
    (old : Proof Δ (PageTest.holds (program k) N p log)) :
    Proof Δ (PageTest.holds (program k) N p (logged (q.index+1) k N x z u A d log y (form q.body))) := by
  let t := stamp (q.index+1) k N x z u A d y
  let r := reference log (form q.body) .zero .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have fr := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail pivot)))
  have obj := mapOne .leftCode (mapOne bindings fr)
  have env := replaceBound len.symmEq (mapOne .succ (Env.peakMap obj).symmEq) (withinNext live)
  have time := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (Birth.timeEq _ _ _)
  have pos := (Fresh.indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ time).eqTrans clock.symmEq)
  have hit := (mapTwo Lists.lookup (.refl p) pos).eqTrans slot₀
  have le : q.index+1 ≤ 7 := by cases q <;> decide
  exact PageTest.append old (install (t := t) (r := r) (Inputs.value hit)
    (firstModes le env (modeOf _ _ _ _ _ _ _ _ _) fuel))

def atRoot (j : Nat) (pol : Program 3) (a log : Term n) :=
  let g := SourceBudget.input (j+1) a
  let src := Batch.Mixed.now (j+1) pol g .zero
  PageTest.holds (program (j+1)) (header g).budget src.log log

def addRoot (j i : Nat) (q : Request) (pol : Program 3) (a log : Term n)
    (le : i ≤ j) (old : Proof Δ (atRoot j pol a log)) :
    Proof Δ (atRoot j pol a (Journal.put j i q (SourceBudget.input (j+1) a) log)) := by
  have data := anchors (Δ := Δ) (j+1) pol a
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact initialEntry q _ _ (slotFrame j i) (envAt _ _ _ le) (.conjLeft (.conjRight data)) link.past clock (fourAtRoot _ _) old

def allRoot (j h : Nat) (pol : Program 3) (a : Term n) (le : h ≤ j+1) :
    Proof Δ (atRoot j pol a (Journal.book j (SourceBudget.input (j+1) a) h)) := by
  induction h with
  | zero => exact PageTest.empty _ _ _
  | succ h ih => exact addRoot j h .collection pol a _ (by omega) (addRoot j h .roofs pol a _ (by omega) (ih (by omega)))

def planRoot (j : Nat) (pol : Program 3) (a : Term n) :
    Proof Δ (atRoot j pol a (read (SourceBudget.input (j+1) a) (Journal.plan j).log)) := by
  rw [Journal.logEq]
  exact allRoot _ _ _ _ (Nat.le_refl _)

def planRootInPRA (j : Nat) (pol : Program 3) :
    Proof (n := 0) [] (.all (atRoot j pol (.var 0)
      (read (SourceBudget.input (j+1) (.var 0)) (Journal.plan j).log))) :=
  .allIntro (planRoot j pol _)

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
