import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectDraw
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge chargeEdge)
variable {args vals certs origin : Term n} {fallback : Program 3}

open ProofTree.Context (branchEnv)

def liveAfter
    (step : Proof Δ (Selected.linked k policy g i z))
    (old : Proof Δ (Env.live (width k (Shelf.saved z)) (Env.obj (Annotation.frame (note z))))) :
    Proof Δ (Env.live (width k (Batch.Mixed.now k policy g (.unary .succ i)).board)
      (Env.obj (ProofTree.Context.resume (note z)))) := by
  let src := Batch.Mixed.now k policy g i
  let q := Shelf.trip (header g).budget z
  have obj := Proof.conjLeft (branchEnv (Δ := Δ) (counter (note z)) (Annotation.frame (note z)))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have more := Merge.leftBound src.board q old
  exact replaceBound ((postWidth k _ _ _).eqTrans (mapOne (Machine.width k) board).symmEq)
    (mapOne .succ (Env.peakMap obj).symmEq) more

def frameAt (k : Nat) (N args certs f : Term n) :=
  receiverFrame (note (selectedKey args certs f)) (valueAt k N args certs f)

def landing (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let src := Batch.Mixed.now k pol g (.unary .succ i)
  let v := frameAt k (header g).budget args certs f
  Formula.conj (ready k init rest fallback scanner a i table log labels tape w shelf args certs f origin)
    (.conj (.eq (Command.pointer src.board) .zero)
    (.conj (Env.live (width k (debit src.board)) (Env.obj v))
      (domain k (firstPage k (header g).budget src) v)))

def land
    (h : Proof Δ (.conj (start k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin)
      (pagesAt k init rest fallback a i log))) :
    Proof Δ (landing k init rest fallback scanner a i table log labels tape w shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let src := Batch.Mixed.now k pol g (.unary .succ i)
  let t := note (selectedKey args certs f)
  have first := prepare h
  have act := Proof.conjLeft (Proof.conjLeft first)
  have ret := Proof.conjLeft act
  have pre := Proof.conjLeft (Proof.conjLeft h)
  have fields := Proof.conjRight (Proof.conjRight pre)
  have routing := Proof.conjRight (Proof.conjRight fields)
  have mode := Proof.conjLeft (Proof.conjRight routing)
  have old := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight old)
  have neg := Proof.conjLeft fields
  have more := PageTest.afterTrip (Proof.conjRight h) old ret neg
  have info := Proof.impElim (useSaved (Proof.conjLeft more)) (Proof.conjLeft routing)
  have saved := Proof.conjRight (Proof.impElim (Proof.conjLeft info) mode)
  have step := Proof.conjLeft (Proof.conjLeft ret)
  have free := freeAfter (j₀ := 7) (by decide) rows neg mode step
  have live := liveAfter step saved
  have details := Proof.conjRight act
  have row := Proof.conjLeft details
  have edge := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight details))))
  have room := Proof.conjLeft (unpackEdge edge)
  have shape := branchEnv (Δ := Δ) (counter t) (Annotation.frame t)
  have bound₀ := Proof.conjRight (liveSlot shape row)
  have len := replaceBound (mapOne Lists.size (Proof.conjLeft shape)).symmEq (.refl _) (hasFirst row)
  exact .conjIntro first (.conjIntro free (.conjIntro
    (replaceBound (Frame.debitWidth k src.board).symmEq (.refl _) (pushLive _ _ live room))
    (domainAtDraw (header g).budget (src := src) (.conjRight (.conjRight first)) len
      (replaceBound (.refl _) (mapOne .succ bound₀.symmEq) (slot row))
      (Answer.retarget bound₀.symmEq edge))))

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
