import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedChallenge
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

/-- Only the selected row needs the old test. Other records in the
same journal can be boundary requests. -/
def fromGuard (guard : Proof Δ (Cert.Vault.Special.Mixed.guarded Seal.Back.replayGate (Annotation.frame t) (Links.target t r)))
    (pages : Proof Δ (SetLog.valid N s labels log))
    (hit : Proof Δ (pointsTo log bound f t r))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (Transfer.Dest.classified N s labels t r) := by
  have success := (fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (Links.notes r) (children r)).elim (Proof.conjRight guard)
  refine .conjIntro (.conjLeft guard) (.conjIntro (.conjLeft success) ?_)
  refine Minimum.Gate.inspect Minimum.Gate.catalog (Proof.conjRight success) ?_ ?_
  · intro A member
    have e : Proof (Formula.eq (.unary (Minimum.Gate.code A) (Links.target t r)) .one :: Δ)
        (Transfer.Dest.minimum t r Minimum.Gate.catalog) :=
      Transfer.Dest.introduce member (Minimum.Gate.read A assumeEq)
    exact .impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ e))))
  · let P := Formula.eq (.unary (SetLog.choose Seal.Regular.Gate.code) (Links.target t r)) .one
    have h : Proof (P :: Δ) P := assumeEq
    refine .impIntro (SetLog.split h ?_ ?_)
    · let Q := SetLog.applies (Links.target t r)
      have yes : Proof (Q :: P :: Δ) Q := assumeEq
      have data := SetLog.fetch (PRA.under Q (PRA.under P pages)) (PRA.under Q (PRA.under P hit))
        (PRA.under Q (PRA.under P zero)) yes
      have e : Proof (Q :: P :: Δ) (Transfer.Dest.setData N s labels t r) :=
        .conjIntro yes (.conjIntro data.shape (.conjIntro data.empty (.conjIntro data.fact data.pages)))
      exact .impIntro (.impIntro (.impIntro (.absurd
        (.impElim (.logical (.premise .zero)) (PRA.under _ (PRA.under _ e))))))
    · have e : Proof (Formula.eq (.unary Seal.Regular.Gate.code (Links.target t r)) .one :: P :: Δ)
          (Transfer.Dest.regular t r) := Seal.Regular.Gate.read assumeEq
      exact .impIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ e))))


def legacy (pages : Proof Δ (SetLog.valid N s labels log))
    (hit : Proof Δ (pointsTo log bound f t r))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (route : Proof Δ (choice k t r)) (no : Proof Δ (specialRow k t r).neg) :
    Proof Δ (Safe.routes N s labels t r) :=
  Safe.routeProof zero (fromGuard (.conjIntro (.conjLeft route)
    (.impElim (.conjRight (.conjRight route)) no)) pages hit zero)

def overFive {m₀ : Nat} (gt : 5 < m₀)
    (eq : Proof Δ (.eq (Service.mode t) (.numeral m₀)))
    (routes : Proof Δ (Safe.routes N s labels t r)) : Proof Δ .falsum := by
  refine Service.dispatch routes ?_ ?_ ?_ ?_ ?_
  · intro e
    exact .impElim (Anchor.distinct m₀ 1 (by omega)) ((PRA.under _ eq.symmEq).eqTrans e)
  · intro e
    exact .impElim (Anchor.distinct m₀ 2 (by omega)) ((PRA.under _ eq.symmEq).eqTrans e)
  · intro e
    exact .impElim (Anchor.distinct m₀ 3 (by omega)) ((PRA.under _ eq.symmEq).eqTrans e)
  · intro e
    exact .impElim (Anchor.distinct m₀ 4 (by omega)) ((PRA.under _ eq.symmEq).eqTrans e)
  · intro e
    exact .impElim (Anchor.distinct m₀ 5 (by omega)) ((PRA.under _ eq.symmEq).eqTrans e)

def largeRoute {m₀ : Nat} (gt : 5 < m₀)
    (eq : Proof Δ (.eq (Service.mode t) (.numeral m₀)))
    (pages : Proof Δ (SetLog.valid N s labels log))
    (hit : Proof Δ (pointsTo log bound f t r))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (route : Proof Δ (choice k t r)) : Proof Δ (specialRow k t r) :=
  Orient.split (specialRow k t r) (.logical (.premise .zero))
    (.absurd (overFive gt (PRA.under _ eq)
      (legacy (PRA.under _ pages) (PRA.under _ hit) (PRA.under _ zero)
        (PRA.under _ route) (.logical (.premise .zero)))))


def tagMode {j₀ : Nat} {A₀ : Aux.F}
    (tag : Proof Δ (tagFor (j₀+1) A₀ f (Annotation.frame t))) :
    Proof Δ (.eq (Service.mode t) (.numeral (j₀+1))) :=
  Service.large ((mapOne .leftCode (mapOne .pred (Proof.conjLeft tag))).eqTrans (headEq _ _))

def largeRequest {m₀ : Nat} (gt : 5 < m₀) (lt : m₀ < 8)
    (eq : Proof Δ (.eq (Service.mode t) (.numeral m₀)))
    (pages : Proof Δ (SetLog.valid N s labels log))
    (hit : Proof Δ (pointsTo log bound f t r))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (route : Proof Δ (choice k t r)) : Proof Δ (boundary k t r) := by
  have rule := largeRoute gt eq pages hit zero route
  refine Orient.split (boundary k t r) (.logical (.premise .zero)) ?_
  have follow := Proof.impElim (PRA.under _ rule) (.logical (.premise .zero))
  have no : Proof ((boundary k t r).neg :: Δ)
      (tagFor 8 graphFormula (sourceF r) (Annotation.frame t)).neg :=
    .impIntro (.impElim (Anchor.distinct m₀ 8 (by omega))
      ((PRA.under _ (PRA.under _ eq.symmEq)).eqTrans (tagMode (j₀ := 7) (.logical (.premise .zero)))))
  have nine := Proof.impElim (Proof.conjLeft follow) no
  exact .absurd (.impElim (Anchor.distinct m₀ 9 (by omega))
    ((PRA.under _ eq.symmEq).eqTrans (tagMode (j₀ := 8) nine)))

def modeOfKind (d₀ : Request) (h : Proof Δ (identifies d₀ f (Annotation.frame t))) :
    Proof Δ (.eq (Service.mode t) (.numeral (d₀.index+1))) :=
  Service.large ((mapOne .leftCode (mapOne .pred (Proof.conjLeft h))).eqTrans (headEq _ _))

def identifyMode (d₀ : Request)
    (eq : Proof Δ (.eq (Service.mode t) (.numeral (d₀.index+1))))
    (row : Proof Δ (boundary k t r)) :
    Proof Δ (identifies d₀ (sourceF r) (Annotation.frame t)) := by
  cases d₀ with
  | roofs =>
    refine Orient.split (identifies .roofs (sourceF r) (Annotation.frame t)) (.logical (.premise .zero)) ?_
    have other := Proof.impElim (PRA.under _ (Proof.conjLeft row)) (.logical (.premise .zero))
    exact .absurd (.impElim (Anchor.distinct 6 7 (by decide))
      ((PRA.under _ eq.symmEq).eqTrans (modeOfKind .collection other)))
  | collection =>
    refine .impElim (.conjLeft row) (.impIntro ?_)
    exact .impElim (Anchor.distinct 7 6 (by decide))
      ((PRA.under _ eq.symmEq).eqTrans (modeOfKind .roofs (.logical (.premise .zero))))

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
