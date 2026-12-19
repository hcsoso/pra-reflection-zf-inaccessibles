import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinResolve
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

def padLength (tape : Term n) (j : Nat) :
    Proof Δ (Internal.lower (size (padLabels tape j)) (size tape)) := by
  induction j with
  | zero => exact withinSelf _
  | succ j ih => exact extendBound (Vault.longer _ _) ih

def addService (N f u b pc w : Term n)
    (len : Proof Δ (.eq (size shelf) (size log)))
    (old : Proof Δ (Scan.holds k labels tape p log shelf)) :
    Proof Δ (Scan.holds k labels tape p (nextLog k N log f u b pc w) (Travel.snoc shelf .zero)) := by
  let t := specialNote k N u b pc w
  let r := specialRef log f
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have eq := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
  have empty : Proof Δ (Vault.checked k labels tape (snapshot k p (Env.get p (Saved.index (Links.target t r)))) (Store.frameOf (Links.target t r)) .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _) (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  exact Scan.append len old (Scan.retag (.refl _) (.refl _) ((Proof.conjLeft (Proof.conjRight eq)).eqTrans ref)
    ((Proof.conjRight (Proof.conjRight eq)).eqTrans (Annotation.tail fields)) (.refl _)
    empty)


def insertion (pc w c : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy (SourceBudget.input k a) (.unary .succ i))
      (History.Insertion.issue k (header (SourceBudget.input k a))
        (Batch.Mixed.now k policy (SourceBudget.input k a) i) x)))
    (post : Proof Δ (Batch.Mixed.Linked.post k policy (SourceBudget.input k a) i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z)))
    (old : Proof Δ (Records.ready k init emit decide scanner a i table log shelf labels))
    (same : policy = Controller.strategy k init emit decide)
    (book : Proof Δ (Book.holds k labels (Batch.Mixed.now k policy (SourceBudget.input k a) i).log log shelf))
    (cells : Proof Δ (Scan.holds k labels tape (Batch.Mixed.now k policy (SourceBudget.input k a) i).log log shelf)) :
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (Scan.holds k (labelsAfter labels w c) (padLabels tape 7) dst.log (finalLog k policy g i log pc w c src) (padLabels shelf 2)) := by
  subst policy
  let pol := Controller.strategy k init emit decide
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g i
  let first := Batch.Mixed.now k pol g (.unary .succ i)
  let second := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let v := width k src.board
  let h := size src.log
  let N := (header g).budget
  have cur := Proof.conjLeft old
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have store := Proof.conjRight (Proof.conjRight old)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur)))
  have carried : Proof Δ (Scan.holds k (labelsAfter labels w c) (padLabels tape 7) dst.log log shelf) := by
    refine Vault.grow ?_ (labelsExtend labels w c) len (.conjRight state) store book (extendsSeven tape) (padLength tape 7) cells
    intro A j u slot
    have start := tripleSlot (src := src) (dst := first) (PRA.under A step) slot
    have left := pairSlot (PRA.under A (Proof.conjLeft post)) start
    have right := pairSlot (PRA.under A (Proof.conjLeft (Proof.conjRight post))) left
    have ret := Proof.conjRight (Proof.conjRight post)
    have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight ret))
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans right
  have left := addService N (leftHole c) first.log (debit first.board) pc (triggerFrame 3 w v c h)
    (.conjLeft store) carried
  have len₁ := (Travel.Birth.length (Δ := Δ) shelf .zero).eqTrans (mapOne .succ (Proof.conjLeft store))
  exact addService N (rightHole c) second.log (debit second.board) pc (triggerFrame 4 w v c h)
    (len₁.eqTrans (Travel.Birth.length _ _).symmEq) left


def collection {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (cells : Proof Δ (Vault.current k (Block.policyAt k init rest decide) a i labels tape log shelf))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (Vault.current k (Block.policyAt k init rest decide) a (Ordinary.bump 4 i)
      (padLabels labels 7) (padLabels tape 7) (logAt k init rest decide a i pc x log w) (snoc shelf .zero)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let first := Batch.Mixed.now k pol g (.unary .succ i)
  let second := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let N := (header g).budget
  have old := Proof.conjLeft (Proof.conjLeft pre)
  have book := Proof.conjLeft (Proof.conjRight pre)
  have cur := Proof.conjLeft old
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have store := Proof.conjRight (Proof.conjRight old)
  have state := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached (Proof.conjLeft cur)))
  have path := Collection.run pre en
  have step := Proof.conjLeft path
  have post := Proof.conjLeft (Proof.conjRight path)
  have carried : Proof Δ (Scan.holds k (padLabels labels 7) (padLabels tape 7) dst.log log shelf) := by
    refine Vault.grow ?_ (extendsSeven labels) len (.conjRight state) store book (extendsSeven tape) (padLength tape 7) cells
    intro A j u slot
    have start := tripleSlot (src := src) (dst := first) (PRA.under A step) slot
    have left := pairSlot (PRA.under A (Proof.conjLeft post)) start
    have right := pairSlot (PRA.under A (Proof.conjLeft (Proof.conjRight post))) left
    have ret := Proof.conjRight (Proof.conjRight post)
    have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight ret))
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans right
  exact addService N (Support.Check.Origin.colHole (firstArg x) (matrixAt x))
    second.log (debit second.board) pc (serviceFrame k src w x) (Proof.conjLeft store) carried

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
