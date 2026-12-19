import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectCommand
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

open Transfer.Dest (pushService)
open TreeScan.ClosedUse (form)

def tagChoice (q : Callback)
    (tag : Proof Δ (.eq (fst w) (tagTerm (q.index+1) .zero)))
    (src : Proof Δ (.eq f (form q.source))) :
    Proof Δ (.imp (tagFor 8 graphFormula f w).neg (tagFor 9 counterFormula f w)) := by
  cases q with
  | graph => exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
      (PRA.under _ (.conjIntro tag src))))
  | counter => exact .impIntro (PRA.under _ (.conjIntro tag src))

def addCallback (q : Callback)
    (N x z u a d y : Term n)
    (price : Proof Δ (Internal.lower N (required (form q.source))))
    (prev : Proof Δ (valid k M s labels log)) :
    Proof Δ (valid k M s labels
      (logged (q.index+1) k N x z u a d log y (form q.source))) := by
  let t := stamp (q.index+1) k N x z u a d y
  let r := reference log (form q.source) .zero .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have counter₀ := Annotation.tail pivot
  have left := Annotation.tail counter₀
  have env := Annotation.tail left
  have fr := Annotation.head env
  have tag := (mapOne .leftCode fr).eqTrans (pairFields.left _ _)
  have src := sourceEq (Δ := Δ) log (form q.source) .zero .zero .zero
  have data := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r))
  have rest := Annotation.tail data
  have pass : Proof Δ (later t r) :=
    .conjIntro (tagChoice q tag src) (.conjIntro (Annotation.head counter₀)
      (.conjIntro (Annotation.head data) (.conjIntro (Annotation.tail env)
        (.conjIntro (Annotation.head rest) (Annotation.tail rest)))))
  have cred := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode
    (Annotation.head pivot)))).eqTrans (Opening.Birth.creditEq _ _ _)
  have cost := replaceBound cred.symmEq (mapOne .succ (mapOne gradeCode src.symmEq)) price
  refine .conjIntro ?_ (SetLog.skip (.conjRight prev) (Permit.skip q.large tag r))
  exact pushService (t := t) (r := r) (.conjLeft prev) (Annotation.head left)
    (.conjIntro (liveEq tag.symmEq (nodeLive _ _))
      (direct ((fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
        (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
        (Links.context r) (Annotation.deps t) (Links.notes r) (children r)).intro
        cost (grantLater k _ _ _ _ _ pass))))



theorem Callback.high (d₀ : Callback) : 7 < d₀.index+1 := by cases d₀ <;> decide

def followMode (d₀ : Callback)
    (eq : Proof Δ (.eq (Service.mode t) (.numeral (d₀.index+1))))
    (h : Proof Δ (specialRow k t r)) :
    Proof Δ (tagFor (d₀.index+1) d₀.source (sourceF r) (Annotation.frame t)) := by
  have big := d₀.high
  have no : Proof Δ (boundary k t r).neg := by
    apply Proof.impIntro
    have row : Proof (boundary k t r :: Δ) (boundary k t r) := .logical (.premise .zero)
    have six : Proof (boundary k t r :: Δ) (identifies .roofs (sourceF r) (Annotation.frame t)).neg :=
      .impIntro (.impElim (Anchor.distinct (d₀.index+1) 6 (by omega))
        ((PRA.under _ (PRA.under _ eq.symmEq)).eqTrans (modeOfKind .roofs (.logical (.premise .zero)))))
    have seven := Proof.impElim (Proof.conjLeft row) six
    exact .impElim (Anchor.distinct (d₀.index+1) 7 (by omega))
      ((PRA.under _ eq.symmEq).eqTrans (modeOfKind .collection seven))
  have possible := Proof.conjLeft (Proof.impElim h no)
  cases d₀ with
  | graph =>
    refine Orient.split (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)) (.logical (.premise .zero)) ?_
    have other := Proof.impElim (PRA.under _ possible) (.logical (.premise .zero))
    exact .absurd (.impElim (Anchor.distinct 8 9 (by decide))
      ((PRA.under _ eq.symmEq).eqTrans (tagMode (j₀ := 8) other)))
  | counter =>
    refine .impElim possible (.impIntro ?_)
    exact .impElim (Anchor.distinct 9 8 (by decide))
      ((PRA.under _ eq.symmEq).eqTrans (tagMode (j₀ := 7) (.logical (.premise .zero))))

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
