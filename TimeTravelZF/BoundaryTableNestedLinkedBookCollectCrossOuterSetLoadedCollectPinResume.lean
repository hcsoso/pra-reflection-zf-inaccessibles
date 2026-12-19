import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPinVault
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

namespace Pin
open Service.Regular
open Service.Regular.Refill

def resumeHere
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (h : Proof Δ (arrived k init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (reg : Proof Δ (regularAt args certs f))
    (eq₀ : Proof Δ (.eq u (Vault.Refill.nextRegister k (policyAt k init rest fallback)
      a i log labels tape shelf args certs f origin))) :
    Proof Δ (.conj (Internal.lower (clock u) (.unary .succ i))
      (state k init rest fallback scanner a table u)) := by
  have result := perform old h reg
  have st := Proof.conjLeft result
  have fired := Proof.conjRight (Proof.conjRight result)
  have done := protectHere old h reg result
  have data := Proof.conjRight (Proof.conjLeft (Proof.conjLeft old))
  have checks := Proof.conjRight (Proof.conjRight data)
  have deep := Proof.conjLeft (Proof.conjRight checks)
  have registered := registerHere deep result
  have hist := Proof.conjLeft registered
  have ins := restartHere deep result
  have link := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft h))
  have firstGrade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight link))))
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight st))
  have reset := Proof.conjRight (Proof.conjRight step)
  have rows := Proof.conjRight (Proof.conjRight reset)
  have ctl := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight rows)))
  have more := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ctl)))
  have secondGrade := Proof.conjLeft (Proof.conjRight more)
  have pair := Proof.conjLeft (Proof.conjLeft fired)
  have thirdGrade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight pair))))
  have eq := thirdGrade.eqTrans (secondGrade.eqTrans firstGrade)
  have grade := replaceBound eq.symmEq (.refl _) (withinSelf .one)
  have guards := Proof.conjRight (Proof.conjLeft old)
  have tests := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight guards)))
  have l := Left.ReserveCheck.Tape.blank (Left.ReserveCheck.Tape.blank (Proof.conjLeft tests))
  have r := Check.Cells.blank (Check.Cells.blank (Proof.conjLeft (Proof.conjRight tests)))
  have funds := Proof.conjLeft done
  have bank := Proof.conjRight funds
  have mobile := Proof.conjRight bank
  have tail := Proof.conjRight done
  have pack := Proof.conjLeft ins
  have more := Proof.conjRight pack
  have rest₀ := Proof.conjRight ins
  have mem := Proof.conjRight rest₀
  have q := Proof.conjRight (Proof.conjRight fired)
  have tick := leftField (leftField eq₀)
  refine .conjIntro (replaceBound tick.symmEq (.refl _)
    (withinPrev (withinPrev (withinSelf _)))) (write eq₀ ?_)
  refine .conjIntro (.conjIntro ?_ ?_)
    (.conjIntro (.conjRight registered) (.conjIntro grade
      (.conjIntro (.conjLeft mem) (.conjIntro (.conjRight mem) (queuedDirect q)))))
  · exact .conjIntro (.conjLeft hist) (.conjIntro (.conjLeft pack)
      (.conjIntro (.conjLeft (.conjRight hist)) (.conjIntro (.conjLeft more)
        (.conjIntro (.conjLeft rest₀) (.conjRight more)))))
  · exact .conjIntro (.conjLeft funds) (.conjIntro (.conjLeft bank)
      (.conjIntro (.conjLeft mobile) (.conjIntro (.conjRight mobile)
        (.conjIntro l (.conjIntro r tail)))))

end Pin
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
