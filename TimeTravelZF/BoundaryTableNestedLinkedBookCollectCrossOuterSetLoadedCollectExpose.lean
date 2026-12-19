import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectRoof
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
open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ bound lowHit rawAnswer graph)

def readOrder (h : Proof Δ (SetReply.certified k N table p b log labels w (joinCode 2 i j) x c))
    (l₀ : Proof Δ (.eq (pt w i) u)) (r₀ : Proof Δ (.eq (pt w j) v)) :
    Proof Δ (boundedEdge (snapshot k p b) u v) := by
  have data := Head.read (Proof.conjLeft h) (Proof.conjLeft (Proof.conjLeft (Proof.conjRight h)))
  have l := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.leftField 2 i j)).eqTrans l₀
  have r := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.rightField 2 i j)).eqTrans r₀
  exact .impElim (.conjRight (.conjRight (Ledger.Physical.reindex l r (.conjLeft data)))) (headEq _ _)

def pointX (x : Term n) := lhs x
def pointY (x : Term n) := lhs (lhs (rhs (rhs x)))
def witnessGraph (x : Term n) := rhs (rhs (lhs (rhs (rhs x))))
def certGraph (c : Term n) := rhs (lhs (lhs (rhs (lhs c))))
def failValue (x : Term n) := rhs (rhs (rhs x))
def failCert (c : Term n) := rhs (rhs (lhs c))

def counterData (k : Nat) (N table p b log labels w x c : Term n) :=
  let s := snapshot k p b
  let v := Env.extended false w (pointX x)
  let u := Env.extended false v (pointY x)
  Formula.conj (Travel.Agreement.agrees s (pointX x) (pointX x))
    (.conj (Service.Regular.membership labels s (pointX x) (pt w (.numeral 2)) (lhs (rhs x)))
    (.conj (Travel.Agreement.agrees s (pointY x) (pointY x))
    (.conj (boundedEdge s (pointY x) (pt w (.numeral 3)))
    (.conj (SetReply.certified k N table p b log labels u (form (graph 1 0 3))
      (witnessGraph x) (certGraph c))
      (SetReply.certified k N table p b log labels v (Exit.neg (form (rawAnswer 0 1 2)))
        (failValue x) (failCert c))))))

/-- The graph proof is under both x and y. The denial is under x
alone. Reading both in the same frame would change the graph. -/
def exposeCounter (h : Proof Δ (SetReply.certified k N table p b log labels w (form counterBody) x c)) :
    Proof Δ (counterData k N table p b log labels w x c) := by
  let v := Env.extended false w (pointX x)
  have outer := SetReply.witness (SetReply.relabel counterEq h)
  have one := SetReply.split (Proof.conjRight outer)
  have member := Proof.conjLeft one
  have two := SetReply.split (Proof.conjRight one)
  have inner := SetReply.witness (Proof.conjLeft two)
  have three := SetReply.split (Proof.conjRight inner)
  have j₀ := (SetReply.shiftPoint (Δ := Δ) v (pointY x) (.numeral 4)).eqTrans
    (SetReply.shiftPoint w (pointX x) (.numeral 3))
  exact .conjIntro (.conjLeft outer) (.conjIntro
    (Service.Regular.literal (.conjLeft member) (.conjLeft (.conjRight member))
      (SetReply.firstPoint _ _) (SetReply.shiftPoint _ _ (.numeral 2)))
    (.conjIntro (.conjLeft inner) (.conjIntro
      (readOrder (.conjLeft three) (SetReply.firstPoint _ _) j₀)
      (.conjIntro (.conjRight three) (.conjRight two)))))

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
