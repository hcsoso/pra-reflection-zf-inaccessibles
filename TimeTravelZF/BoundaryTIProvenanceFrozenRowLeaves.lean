import TimeTravelZF.BoundaryTIProvenanceFrozenDrawTable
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

namespace Bank
open Ledger Path.Retain

def beginService
    (old : Proof Δ (Reentry.register k init (ticket (tickets (Numeric.FreshBank.chain k rest))) (continuation k fallback) scanner a table u))
    (hit : Proof Δ (enabledAt (Numeric.Menu.gate (Numeric.FreshBank.siteKey)) u))
    (route : Routes Δ u fallback (Numeric.FreshBank.replyCode k)) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.FreshBank.chain k rest))) (continuation k fallback) scanner a table
        (beginAt k init rest fallback a u)) := by
    have data := (Numeric.FreshBank.detect (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    refine beginCall old data ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (Numeric.FreshBank.replyEq k i v g reg _ _ _ _ _ _ _ _)

end Bank

namespace Roof
open Ledger Path.Retain

def beginService
    (old : Proof Δ (Reentry.register k init (ticket (tickets (Numeric.Common.chain k rest))) (continuation k fallback) scanner a table u))
    (hit : Proof Δ (enabledAt (Numeric.Menu.gate (Numeric.Common.siteKey)) u))
    (route : Routes Δ u fallback (Numeric.Common.replyCode k)) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.Common.chain k rest))) (continuation k fallback) scanner a table
        (beginAt k init rest fallback a u)) := by
    have data := (Numeric.Common.detect (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    refine beginCall old data ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (Numeric.Common.replyEq k i v g reg _ _ _ _ _ _ _ _)

end Roof

namespace SupplyRow
open Ledger Path.Retain
set_option maxHeartbeats 770000
variable {op : Numeric.SupplyRow.Op} {o m : Nat}

def beginService (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (Reentry.register k init (ticket (tickets (Numeric.SupplyRow.chain k rest))) (continuation k fallback) scanner a table u))
    (hit : Proof Δ (enabledAt (Numeric.Menu.gate (op.siteKey Γ)) u))
    (route : Routes Δ u fallback (op.replyCode k)) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.SupplyRow.chain k rest))) (continuation k fallback) scanner a table
        (beginAt op k init rest fallback a u)) := by
    have data := (Numeric.SupplyRow.Op.detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    refine beginCall ok old data ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (op.replyEq k i v g reg _ _ _ _ _ _ _ _)

end SupplyRow

namespace UpRow
set_option maxHeartbeats 650000
variable {op : Numeric.UpRow.Op} {o m : Nat}

def beginService (ok : (op.tree).check o m Γ = true)
    (old : Proof Δ (Reentry.register k init (ticket (tickets (Numeric.UpRow.chain k rest))) (continuation k fallback) scanner a table u))
    (hit : Proof Δ (enabledAt (Numeric.Menu.gate (op.siteKey Γ)) u))
    (route : Routes Δ u fallback (op.replyCode)) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.UpRow.chain k rest))) (continuation k fallback) scanner a table
        (Numeric.UpRow.Op.beginAt op u)) := by
    have data := (Numeric.UpRow.Op.detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    refine beginCall ok old data ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (Numeric.UpRow.Op.replyEq op i v g reg _ _ _ _ _ _ _ _)

end UpRow

namespace GapLeaf
set_option maxHeartbeats 550000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.GapLeaf.Op} {o m : Nat} {eqn : Aux.Equation}

def beginService {yes : Bool} (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (register k init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation k fallback) scanner a table u))
    (data : Proof Δ (op.test Γ (Read.subject u) (Read.context u)))
    (route : Menu.Routes Δ u fallback op.replyCode)
    (choice : Proof Δ (op.branch (Numeric.GapLeaf.Op.ownerAt u) yes)) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation k fallback) scanner a table
      (Numeric.GapLeaf.Op.beginAt op u yes)) := by
    have same := (Proof.conjRight data).symmEq
    refine OrdinaryRoute.afterPair
      (draw data old) (Numeric.GapLeaf.Op.denies ok same yes) ?_ ?_ ?_
    · intro i v g reg
      exact (route i v g reg).eqTrans (Numeric.GapLeaf.Op.replyEq choice i v g reg _ _ _ _ _ _ _)
    · intro N p b rows
      exact Numeric.GapLeaf.Op.supply ok same choice rows
    · intro N p b _ valid
      exact Numeric.GapLeaf.Op.mobile op yes valid

end GapLeaf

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
