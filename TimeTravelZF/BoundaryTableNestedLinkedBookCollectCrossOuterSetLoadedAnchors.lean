import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedPrice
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

def keyAtRoot (k : Nat) (g : Term n) :=
  let h := header g
  Series.handle k h.budget h.archive h.base h.height 2

def marker (k : Nat) (g : Term n) :=
  let h := header g
  Series.handle k h.budget h.archive h.base h.height 3

def priorBoard (k : Nat) (g : Term n) :=
  let h := header g
  Series.body k h.budget h.archive h.base h.height 3

def tickAt (k : Nat) (g : Term n) (i : Nat) :=
  let h := header g
  time k h.budget h.archive h.base h.height i

def anchors (k : Nat) (pol : Program 3) (a : Term n) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k pol g .zero
    Proof Δ (pairAtLevel k (header g).budget src.log src.board (keyAtRoot k g) (marker k g)
      (priorBoard k g) (header g).height (tickAt k g 2) (tickAt k g 3)) := by
  let g := SourceBudget.input k a
  let h := header g
  have raw := (Batch.Mixed.startEq (Δ := Δ) k pol g).eqTrans (Generate.seedEq _ _ _)
  have fields := leftField (leftField raw)
  have link := ChoiceBatch.register k h.budget h.archive h.base h.height 2
    (leftField fields) (rightField fields)
  have next := Series.next (Δ := Δ) k h.budget h.archive h.base h.height 2
  have clock : Proof Δ (.eq (tickAt k g 3) (.unary .succ (tickAt k g 2))) :=
    Target.appendSize _ _
  have saved := batchControl (Δ := Δ) k h.budget h.archive h.base h.height 3
  have base : Proof Δ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  have free := (rightField (saved.eqTrans base)).eqTrans
    (readRoot k (.unary (SourceBudget.fuel k) a) a).pin
  exact .conjIntro link (.conjIntro next (.conjIntro next
    (.conjIntro clock (.conjIntro free (MixedDiagonal.beginAt k pol g)))))

def keyBound (k : Nat) (g : Term n) :
    Proof Δ (Internal.lower (keyAtRoot k g) (.numeral k)) :=
  fitOfGap (widthEq k _).symmEq

def pushLive (y t : Term n) (prev : Proof Δ (Env.live x (Env.obj y)))
    (room : Proof Δ (Internal.lower x (.unary .succ t))) :
    Proof Δ (Env.live x (Env.obj (Env.extended false y t))) := by
  have e := Env.peakMap (Proof.conjLeft (Env.extendEq (Δ := Δ) false y t))
  exact replaceBound (.refl _) (mapOne .succ e.symmEq) (Env.extend room prev)

def olderLive (g : Term n) (j : Nat) (lt : j < k) (i : Nat) (y : Term n)
    (live : Proof Δ (Env.live (keyAtRoot k g) (Env.obj y))) :
    Proof Δ (Env.live (keyAtRoot k g) (Env.obj (older j y i))) := by
  induction j generalizing y with
  | zero => exact live
  | succ j ih =>
    rw [older]
    split
    · exact ih (by omega) _ (pushLive _ _ live
        (extendBound (keyBound k g) (Raise.numeralLe _ _ lt)))
    · exact live

def envAt (m j : Nat) (g : Term n) {i₀ : Nat} (hi : i₀ ≤ j) :
    Proof Δ (Env.live (keyAtRoot (j+1) g)
      (Env.obj (field m (extend (older j Reindex.emptyFrame i₀) i₀)))) := by
  have le := keyBound (Δ := Δ) (j+1) g
  have empty := Env.emptyLive (extendBound le (Raise.numeralLe 1 (j+1) (by omega)))
  have e := Env.peakMap (Ledger.emptyObjects (Δ := Δ))
  have old := olderLive (k := j+1) g j (by omega) i₀ Reindex.emptyFrame
    (replaceBound (.refl _) (mapOne .succ e.symmEq) empty)
  have cur := pushLive _ (.numeral i₀) old (extendBound le (Raise.numeralLe (i₀+1) (j+1) (by omega)))
  exact replaceBound (.refl _) (mapOne .succ (Env.peakMap (.conjLeft (fieldEq m _)))) cur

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
