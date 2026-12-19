import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectNextRun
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


def rep (w : Term n) := pt w .zero
def prior (w : Term n) := Term.unary .pred (rep w)
def tick (k : Nat) (b w : Term n) := Return.tick (Command.atDot k b (prior w))

def pairData (h₀ : Proof Δ (reserve k N b w)) :
    Proof Δ (reservePair k N b (pt w (.numeral 2)) (pt w (.numeral 3))
      (prior w) (rep w) (tick k b w)) :=
  .conjRight (.conjRight (.conjRight (.conjRight (.conjRight h₀))))

def keyRecord (k : Nat) (N b w : Term n) :=
  dot (pt w (.numeral 3)) .one (tick k b w) N (Grid.indices (prior w))

def joined (k : Nat) (N p b w : Term n) :=
  Return.joined k N p (debit b) (keyRecord k N b w) (prior w) (rep w)

def guards (p : Term n) (paid : Proof Δ (nonzeroTerm N))
    (old : Proof Δ (reserve k N b w)) :
    let u := debit b
    let r := prior w
    let a := keyRecord k N b w
    Return.Guards Δ k N (savedPage p u) (Return.now k N p u) r (rep w) (width k u) r
      a (Return.marker k N p u) u a r := by
  have data := Proof.conjRight (LocalPair.pay (pairData old))
  have hit := Proof.conjLeft data
  exact Return.freshGuards p paid (Paste.boundOf hit) hit (Reserve.amount _ _ _ _)
    (.conjLeft (.conjRight (.conjRight data)))

def below (old : Proof Δ (reserve k N b w))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k p b)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) x (pt w (.numeral 2)))) :
    Proof Δ (boundedEdge (snapshot k p (debit b)) x (prior w)) := by
  have data := pairData old
  have hit := Proof.conjLeft (Proof.conjRight data)
  have lt := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact chargeEdge (Ledger.Floyd.orderTrans closed edge
    (projectEdge p (.conjLeft data) (Paste.boundOf hit) lt))

def agreeInput (old : Proof Δ (reserve k N b w))
    (closed : Proof Δ (Ledger.Floyd.boardClosed (snapshot k p b)))
    (edge : Proof Δ (boundedEdge (snapshot k p b) x (pt w (.numeral 2)))) :
    Proof Δ (Return.same (joined k N p b w) x (Merge.image k (debit b) x)) := by
  have data := unpackEdge (below old closed edge)
  exact Merge.input N p _ _ (.conjLeft data) (.conjRight (.conjRight data))

def agreeParameter (p : Term n) (old : Proof Δ (reserve k N b w))
    (lt : Proof Δ (Internal.lower (prior w) (.unary .succ f))) :
    Proof Δ (Return.same (joined k N p b w) f (Merge.image k (debit b) f)) := by
  have hit := Proof.conjLeft (Proof.conjRight (LocalPair.pay (pairData old)))
  have live₀ := extendBound (Paste.boundOf hit) (withinNext lt)
  exact Merge.parameter N p _ _ live₀
    (Reserve.entry _ _ _ (Travel.Agreement.rangeSlot lt))

/-- The witness may be at a strictly higher level than the original domain. -/
def covers (p : Term n) (old : Proof Δ (reserve k N b w))
    (hy : Proof Δ (inBoard k b y)) (cap : Proof Δ (Internal.lower (pt w (.numeral 3)) (Permanent.level k b y))) :
    Proof Δ (mem (down (joined k N p b w)) (pair y (Merge.image k (debit b) (rep w)))) := by
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight (LocalPair.pay (pairData old))))
  exact Merge.witness N p _ _ (Batch.chargedLive hy) (Paste.boundOf hit) hit
    (replaceBound (.refl _) (Frame.debitLevel hy).symmEq cap)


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
