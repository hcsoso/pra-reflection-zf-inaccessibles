import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectRead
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

variable {args vals certs origin : Term n} {fallback : Program 3}

def pagesAt (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i log : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  PageTest.holds (program k) (header g).budget (Batch.Mixed.now k pol g i).log log

def fuelFrom (h : Proof Δ (PageTest.atSaved (program k) N z))
    (zero : Proof Δ (.eq (Annotation.left (note z)) .zero))
    (mode : Proof Δ (.eq (Service.mode (note z)) (.numeral 7))) :
    Proof Δ (Internal.lower (Frame.fuel (Shelf.saved z)) (.numeral 4)) :=
  .conjLeft (.impElim (.conjLeft (.impElim (useSaved h) zero)) mode)

def domainFrom (h : Proof Δ (PageTest.atSaved (program k) N z))
    (zero : Proof Δ (.eq (Annotation.left (note z)) .zero))
    (mode : Proof Δ (.eq (Service.mode (note z)) (.numeral 8))) :
    Proof Δ (domain k (Shelf.saved z) (Annotation.frame (note z))) :=
  .conjLeft (.impElim (.conjLeft (.conjRight (.impElim (useSaved h) zero))) mode)

def pairFrom (h : Proof Δ (PageTest.atSaved (program k) N z))
    (zero : Proof Δ (.eq (Annotation.left (note z)) .zero))
    (mode : Proof Δ (.eq (Service.mode (note z)) (.numeral 9))) :
    Proof Δ (reserve k N (Shelf.saved z) (Annotation.frame (note z))) :=
  .impElim (.conjRight (.conjRight (.impElim (useSaved h) zero))) mode

def fuelReturn (step : Proof Δ (Selected.linked k policy g i z))
    (funds : Proof Δ (Internal.lower (Frame.fuel (Shelf.saved z)) x)) :
    Proof Δ (Internal.lower (Frame.fuel (Batch.Mixed.now k policy g (.unary .succ i)).board) x) := by
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  exact replaceBound (mapOne .leftCode ctl).symmEq (.refl _) funds

def ready (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let j := Term.unary .succ i
  Formula.conj (received k init rest fallback scanner a i table log labels tape w shelf args certs f origin)
    (.conj (pagesAt k init rest fallback a j log)
      (Internal.lower (Frame.fuel (Batch.Mixed.now k pol g j).board) (.numeral 4)))

def prepare
    (h : Proof Δ (.conj (start k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)
      (pagesAt k init rest fallback a i log))) :
    Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  have result₀ := receive (Proof.conjLeft h)
  have pre := Proof.conjLeft (Proof.conjLeft h)
  have ret := Proof.conjLeft (Proof.conjLeft result₀)
  have fields := Proof.conjRight (Proof.conjRight pre)
  have routing := Proof.conjRight (Proof.conjRight fields)
  have more := PageTest.afterTrip (Proof.conjRight h) (Proof.conjLeft pre) ret (Proof.conjLeft fields)
  have paid := fuelFrom (Proof.conjLeft more) (Proof.conjLeft routing) (Proof.conjLeft (Proof.conjRight routing))
  exact .conjIntro result₀ (.conjIntro (.conjRight more)
    (fuelReturn (.conjLeft (.conjLeft ret)) paid))

def prepareInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (.conj (start k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
          (pagesAt k init rest fallback (.var 12) (.var 11) (.var 9)))
        (ready k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (prepare (vals := .var 3) (.logical (.premise .zero)))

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
