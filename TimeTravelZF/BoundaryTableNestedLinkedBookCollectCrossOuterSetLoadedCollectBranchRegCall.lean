import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchRegCode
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

namespace Regular
open Ledger Path.Retain
set_option maxHeartbeats 600000
variable {op : Numeric.RegularLeaf.Op} {o m m₀ : Nat}
def beginCall (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.RegularLeaf.chain k rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (op.test Γ x ctx))
    : Proof Δ (Shared.state k init (ticket (tickets (Numeric.RegularLeaf.chain k rest))) (continuation k fallback) scanner a table
      (op.start k (policyAt k init rest fallback) a i tape pc x log labels w shelf ctx xs cs)) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let y := Facts.pt w (.numeral op.member)
  let N := (header g).budget
  have cmd := Regular.execute old (Numeric.RegularLeaf.Op.shape hit)
  have safe := Proof.conjRight (Proof.conjLeft old)
  have state := Proof.conjLeft (Proof.conjLeft old)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have rows := Proof.conjLeft (Proof.conjRight state)
  have info := Proof.conjRight (Proof.conjRight state)
  have checks := Proof.conjLeft (Proof.conjRight info)
  have deep := Proof.conjRight (Proof.conjRight info)
  have facts := Numeric.RegularLeaf.Op.premises ok (Proof.conjRight hit).symmEq
  have yes := Proof.conjLeft facts
  have no := Proof.conjRight facts
  have ready : Proof Δ (Synthesis.ready k (header g).budget table src.log src.board log
      (size log) w ctx xs cs labels) :=
    .conjIntro rows (.conjIntro checks (.conjRight deep))
  have member := Service.Regular.literal (Join.align rows yes) (.conjLeft (Synthesis.align ready yes)) (.refl _) (.refl _)
  have edge := Proof.conjLeft member
  have pin := Proof.conjLeft (Proof.conjLeft (Proof.conjRight site))
  have board := replaceBound (Prefix.Check.countEq (Supply.archive k src.log) k src.board) (.refl _) (.conjLeft edge)
  have allow : Proof Δ (Frame.mayPin k src.board y) :=
    .conjIntro board (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ pin))))
  have result := Shared.Pin.advance (Proof.conjLeft state) (.conjLeft info) (.conjLeft cmd) allow
  have reset := Proof.conjRight (Proof.conjRight (Proof.conjLeft result))
  have fields := Proof.conjRight (Proof.conjRight reset)
  have eq := Proof.conjLeft (Proof.conjRight fields)
  have pages := Proof.conjLeft fields

  have range := Service.Regular.Initial.rangeOfScope (Links.formulaEq (.refl _))
    (Prepare.denyScope rows no)
  have entry := Regular.start op.container old range yes no (.conjLeft cmd)
  have prev := Proof.conjLeft entry
  have book := Proof.conjLeft (Proof.conjRight entry)
  have controls := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight entry)))
  have cand := Proof.conjLeft controls
  have draw := Shared.Pin.draw prev book (.conjLeft (.conjRight cmd))
    (Service.Regular.Refill.available (.conjRight (.conjRight cand)))
  have bank := Proof.conjRight safe
  have paid := Proof.conjRight bank
  have links := Proof.conjRight paid
  have tapes := Proof.conjRight links
  have cells := Proof.conjRight (Proof.conjRight tapes)
  have checked := Proof.conjRight cells
  have neg := Numeric.RegularLeaf.Op.denial checked no
  have lit := Numeric.GraphLeaf.readSeal rows checked yes
  have cur := Proof.conjLeft (Proof.conjLeft state)
  have pass := Proof.conjLeft cur
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have ids := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have sync := syncSaved len (Clocked.reached pass) (Proof.conjLeft ids)
  have next := Refill.keep (s := snapshot k src.log src.board)
    (t := snapshot k src.log (Frame.refilled N src.board y))
    (L := labels) (H := tape) (fun h => Service.Regular.Refill.keepDot N y h)
    (Service.Regular.Refill.directed k N src.log src.board y)
    (fun h => h) (fun h => h) (withinSelf _) sync (.conjLeft (.conjRight edge)) lit
  have deps := Scan.retag (Paste.viewEq k pages eq) (.refl _) (.refl _) (.refl _) (.refl _)
    (Refill.prepareRows (Inputs.pick ctx xs op.denied) neg next)
  have funds : Proof Δ (Refill.finance k labels tape N dst.log table log) :=
    .conjIntro (.conjLeft safe)
      (.conjIntro ((Proof.conjLeft bank).eqTrans (mapOne Lists.size pages.symmEq))
        (.conjIntro (MobilePair.Bank.rebase pages (.conjLeft paid)) (.conjLeft links)))
  have done := Refill.finish (A := a) (policy := pol) (i := .unary .succ i) (.conjLeft draw)
    (len.eqTrans (mapOne Lists.size pages.symmEq)) (.conjRight (.conjRight prev))
    book (Refill.relocateScan pages (.conjLeft cells)) (.conjRight controls) deps neg cand funds
  have audit := PageTest.grow (op := Collect.program k)
    (fun h => BankTrace.replaceSlot (PRA.under _ pages) h)
    (.conjRight (.conjRight (.conjLeft state))) (.conjLeft (.conjRight old))
  have result₀ := Regular.prepare entry audit (.conjLeft (.conjRight cmd))
  have armed := Proof.conjRight result₀
  have hist := Proof.conjRight armed
  have cont := Proof.conjRight hist
  have ins := Proof.conjRight cont
  have l := Left.ReserveCheck.Tape.blank (Left.ReserveCheck.Tape.blank (Proof.conjLeft tapes))
  have r := Check.Cells.blank (Check.Cells.blank (Proof.conjLeft (Proof.conjRight tapes)))
  have money := Proof.conjLeft done
  have bank₀ := Proof.conjRight money
  have mobile := Proof.conjRight bank₀
  have tail := Proof.conjRight done
  have pack := Proof.conjLeft ins
  have more := Proof.conjRight pack
  have rest₀ := Proof.conjRight ins
  have mem := Proof.conjRight rest₀
  refine Shared.write (.refl _) (.conjIntro (.conjIntro ?_ ?_)
    (.conjIntro (.conjLeft result₀) (.conjIntro (.conjLeft cont)
      (.conjIntro (.conjLeft mem) (.conjIntro (.conjRight mem) (queuedDirect (.conjRight (.conjRight cmd))))))))
  · exact .conjIntro (.conjLeft armed) (.conjIntro (.conjLeft pack)
      (.conjIntro (.conjLeft hist) (.conjIntro (.conjLeft more)
        (.conjIntro (.conjLeft rest₀) (.conjRight more)))))
  · exact .conjIntro (.conjLeft money) (.conjIntro (.conjLeft bank₀)
      (.conjIntro (.conjLeft mobile) (.conjIntro (.conjRight mobile)
        (.conjIntro l (.conjIntro r tail)))))

end Regular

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
