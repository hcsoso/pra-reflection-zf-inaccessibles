import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchInstance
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

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)

namespace Binder
open Source.Quote (form)
variable {A₀ : Aux.F}

def descend (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (old : Proof Δ (branchAt k init (ticket (tickets rest)) (continuation k fallback) scanner
      a i table pc x log labels tape w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (unaryCell 8 (val (form A₀)) ctx (lhs x))))
    (hit : Proof Δ (mem ctx (tagTerm 11 (val (form A₀)))))
    (child : Proof Δ (TreeScan.provesAt scanner (lhs x) (Numeric.context Γ (val (form A₀)))))
    (route : Numeric.selected Γ A₀ fallback pc x w ctx xs cs log shelf Δ) :
    let t := Numeric.destination Γ (val (form A₀)) i tape pc x log labels w shelf ctx xs cs
    Proof Δ (register k init (ticket (tickets rest)) (continuation k fallback) scanner a table t) := by
  let d := val (n := n) (form A₀)
  let z := lhs (Numeric.pick ctx xs d)
  have pulse := play (.inl rfl) old shape
  have packed := Proof.conjLeft pulse
  have data := Proof.conjLeft packed
  have rows := Proof.conjLeft (Proof.conjRight data)
  have saved := Proof.conjRight (Proof.conjRight data)
  have deep := Proof.conjRight (Proof.conjRight saved)
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight pulse))
  have move := Proof.conjLeft info
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have fit := WidthScan.numberWitnessPart (WidthScan.change shape (.refl _) (.conjLeft (.conjRight frame)))
  have wd := mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) true w z))
  have canonical := shape.eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl _) (Forward.arg shape).symmEq) (.refl _))) (.refl _))
  have localChild := Unary.descendWith (W := Numeric.env w ctx xs d) site canonical move
    (fun h => Env.numberLive z h) (WidthScan.change (.refl _) wd.symmEq fit) child
  have guard := Numeric.protect rows (.conjRight packed) same hit
  refine Reentry.put (.refl _) (.conjIntro (.conjIntro ?_ guard)
    (.conjIntro (.conjLeft (.conjRight pulse))
      (.conjIntro localChild ((Proof.conjRight info).eqTrans (route _ _ _ _)))))
  exact .conjIntro (.conjLeft data) (.conjIntro (Numeric.openShelf same rows hit)
    (.conjIntro (.conjLeft saved) (.conjIntro (Numeric.openTail same rows (.conjLeft (.conjRight saved)) hit)
      (Numeric.openDeep same rows deep hit))))

def witness (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (Γ : Aux.Ctx) (A : Aux.F) : Entry k init rest scanner where
  key := Numeric.Menu.siteKey scanner Γ A
  reply := Numeric.witnessCode Γ A
  shadow := fun _ => Numeric.Menu.binderCode Γ A
  correct := by
    intro m Ξ fallback a table j u old _ hit route
    have ok := (Numeric.Menu.detect scanner Γ A (subject u) (Read.context u)).take
      ((gateEq _ _).symmEq.eqTrans hit)
    have data := Proof.conjRight ok
    refine DispatchAll.transport (Numeric.Menu.binderEq Γ A a j u) ?_
    have top := Proof.refl (Δ := Ξ) (Numeric.Menu.binderRows Γ A u)
    refine Proof.conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinSelf _))
    refine descend (A₀ := A) (Γ := Γ) (Proof.conjLeft ok) old
      (.conjLeft data) (.conjLeft (.conjRight data)) (.conjRight (.conjRight data)) ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (Numeric.witnessEq Γ A i v g reg _ _ _ _ _ _ _ _)


end Binder

end Table

end OrdinaryRoute

end Reentry
end Shared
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
