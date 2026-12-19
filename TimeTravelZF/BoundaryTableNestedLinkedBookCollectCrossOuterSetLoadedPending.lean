import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedLand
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

variable {args certs vals : Term n} {fallback : Program 3}
def pending (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let j := Term.unary .succ i
  let dst := Batch.Mixed.now k pol g j
  let z := selectedKey args certs f
  let N := (header g).budget
  let code := pair (Batch.Mixed.reg k pol g j) (pair (Control.callState args certs f log shelf) origin)
  Formula.conj (landedAt k init (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
      (Service.update k fallback) scanner a i table log labels w shelf f z)
    (.conj (.eq (Annotation.left (note z)) .zero)
    (.conj (choice k (note z) (refAt (fst z)))
    (.conj (Returning.delivered k N table log (size log) labels args certs f dst)
      (.eq (Block.queued k init (Service.emitAt k rest) (Service.update k fallback) g j) (tagged 9 code)))))

def dispatchFrom {origin : Term n}
    (old : Proof Δ (records (combined k) k init (Block.tickets k (Service.emitAt k rest))
      (Block.updatesAt (Service.update k fallback)) scanner a i table log shelf labels))
    (book : Proof Δ (Book.current k init (Service.emitAt k rest) (Service.update k fallback) a i labels log shelf))
    (grade : Proof Δ (Internal.lower (Batch.Mixed.now k (Block.policyAt k init (Service.emitAt k rest)
      (Service.update k fallback)) (SourceBudget.input k a) i).grade .one))
    (rows : let g := SourceBudget.input k a
            let src := Batch.Mixed.now k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i
            Proof Δ (Shelf.valid k (header g).budget table src.log src.board log (size log) w args vals certs))
    (chk : let g := SourceBudget.input k a
           let src := Batch.Mixed.now k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)) g i
           Proof Δ (Tail.checks labels (snapshot k src.log src.board) args vals certs))
    (deny : Proof Δ (mem args (Exit.neg f))) (hit : Proof Δ (mem args f))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (q : Proof Δ (.eq (Block.queued k init (Service.emitAt k rest) (Service.update k fallback) (SourceBudget.input k a) i) (waiting (Control.callState args certs f log shelf) origin))) :
    Proof Δ (pending k init rest fallback scanner a i table log labels w shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  have passed := Proof.conjLeft (Proof.conjLeft old)
  have active := Proof.conjLeft (Batch.Mixed.reached passed)
  have done := Service.land q passed active grade rows deny
  have landed := fromLinked (Proof.conjLeft (Service.commands q)) done old
    book rows deny
  have pack := Proof.conjRight (Proof.conjRight (Proof.conjRight landed))
  have caller := Proof.conjLeft pack
  have route := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight caller))) zero
  have matchAtDst := Proof.conjLeft (Proof.conjRight pack)
  have returned := Returning.deliver (g := g) (policy := pol) (i := i) rows chk deny hit done matchAtDst
  have queue := (Proof.conjRight (Controller.output q)).eqTrans (Service.forward k fallback _ _ _ _)
  exact .conjIntro landed (.conjIntro zero (.conjIntro route (.conjIntro returned queue)))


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
