import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLegacyRoute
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

namespace SetCalls
open Collection.Service (modeCode modeEq)


def issued (d : Nat) (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i log shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let j := Term.unary .succ i
  let v := Batch.Mixed.reg k pol g j
  let q := Service.request v args certs f log shelf origin
  let act := Batch.Mixed.action k pol g j
  let reply := Block.queued k init (Service.emitAt k (emitCode k rest))
    (Service.update k (updateCode k fallback)) g (.unary .succ j)
  match d with
  | 0 => Formula.conj (.eq act (MobilePair.Left.payloadAt k v g args certs f))
      (.eq reply (MobilePair.Left.Queue.answer k v g args certs f log shelf origin))
  | 1 => Formula.conj (Batch.Mixed.atPair k pol g j)
      (.eq reply (Ticket.LaunchPair.target k g v args certs f log shelf origin))
  | _ => Formula.conj (.eq act (Batch.Mixed.original
        (Command.issueDraw k (Generate.decode v).board (Permanent.roof .zero))))
      (.eq reply (tagged 18 (pair (pair v .zero) q)))

def issue {d : Nat} (small : d < 3)
    (h : Proof Δ (arrived k init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (kind : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral (d+3)))) :
    Proof Δ (issued d k init rest fallback a i log shelf args certs f origin) := by
  let g := SourceBudget.input k a
  let v := Batch.Mixed.reg k (policyAt k init rest fallback) g (.unary .succ i)
  have pre := Proof.conjLeft h
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight pre)))
  have cmd := commands small q kind
  have left := Proof.conjLeft cmd
  have right := Proof.conjRight cmd
  have tag := (modeEq v args certs f log shelf origin).eqTrans kind
  match d with
  | 0 =>
    exact .conjIntro (left.eqTrans (MobilePair.Left.send k (Cutting.ticket k) _ _ _ _ log shelf origin kind))
      (right.eqTrans (MobilePair.Left.Queue.reply k Driver.hold _ _ _ _ log shelf origin kind))
  | 1 =>
    exact .conjIntro (left.eqTrans (Ticket.command k _ _ _ _ tag))
      (right.eqTrans ((Service.Least.Routing.skipTwo (d := 1) _ _ _ _ _ tag).eqTrans
        ((Ticket.selectFour _ _ _ _ _ tag).eqTrans (Ticket.LaunchPair.execute k _ _ _ _ _ _ _ _ _ _))))
  | 2 =>
    exact .conjIntro (left.eqTrans (Driver.send k _ _ _ tag)) (right.eqTrans (Driver.reply k _ _ _ _ tag))

  | d+3 => exact False.elim (by omega)

def routesAt (k : Nat) (pol : Program 3) (a i labels args certs f : Term n) :=
  let g := SourceBudget.input k a
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let z := selectedKey args certs f
  Safe.routes (header g).budget (snapshot k dst.log dst.board) labels (note z) (refAt (fst z))

def recoverRoutes (h : Proof Δ (landed k init rest fallback scanner a table t))
    (zero : Proof Δ (waitingAt t)) (no : Proof Δ (skipped t)) :
    Proof Δ (routesAt k (policyAt k init rest fallback) a (clock t) (snd (papers t))
      (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))) := by
  have pre := Proof.conjLeft (Proof.conjRight h)
  have row := Proof.conjRight (Proof.conjLeft pre)
  have cur := Proof.conjLeft (Proof.conjLeft row)
  have pages := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight cur)))
  have caller := Proof.conjLeft (Proof.conjRight (Proof.conjRight row))
  exact legacy pages (.conjLeft caller) zero (.conjLeft (.conjRight (.conjRight pre)))
    (exclude k _ zero no)

end SetCalls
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
