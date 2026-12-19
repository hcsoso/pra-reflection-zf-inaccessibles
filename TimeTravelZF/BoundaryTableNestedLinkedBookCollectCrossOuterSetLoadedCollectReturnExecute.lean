import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnTicket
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


def dispatched (j : Nat)
    (at₀ : Proof Δ (counterAt j init (LocalPair.sendLocal j (Driver.tailAt j rest))
      (LocalPair.respondLocal j fallback) scanner a i table log labels tape w shelf args certs f origin)) :
    let g := SourceBudget.input j a
    let em := Service.emitAt j (LocalPair.sendLocal j (Driver.tailAt j rest))
    let back := Service.update j (LocalPair.respondLocal j fallback)
    let pol := Block.policyAt j init em back
    let v := Batch.Mixed.reg j pol g (.unary .succ i)
    Proof Δ (.conj (instructions j init (LocalPair.sendLocal j (Driver.tailAt j rest))
      (LocalPair.respondLocal j fallback) a i args certs f)
      (.eq (Block.queued j init em back g (Ordinary.bump 2 i))
        (tagged 18 (pair (pair v .zero) (Service.request v args certs f log shelf origin))))) := by
  let k := j
  let g := SourceBudget.input k a
  let send₀ := LocalPair.sendLocal k (Driver.tailAt k rest)
  let pol := Block.policyAt k init (Service.emitAt k send₀) (Service.update k (LocalPair.respondLocal k fallback))
  let m := Term.unary .succ i
  let v := Batch.Mixed.reg k pol g m
  let u := Batch.Mixed.reg k pol g (.unary .succ m)
  have info := Proof.conjLeft at₀
  have ret := Proof.conjLeft info
  have kind := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight info)))
  have queue := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ret)))
  have mode := (Service.modeEq v args certs f log shelf origin).eqTrans kind
  have out := Controller.output queue
  let sm := Permit.route 9 (Cutting.ticket k) (Driver.dispatch k)
  let se := Permit.route 8 LocalPair.ticket sm
  let other := LocalPair.dispatchAt k (Driver.dispatch k)
  let tail := switchAt 20 Block.roofTicket (Driver.tailAt k rest)
  let final₀ := switchAt 17 Block.roofTicket
    (switchAt 4 (Service.Regular.Initial.choose Service.Regular.Initial.reset tail) tail)
  have first := (Proof.conjLeft out).eqTrans (Service.Regular.trigger k (Call.minEmit k other)
    (Service.Regular.Refill.roof final₀) _ _ _ _)
  have skip := first.eqTrans (Service.Regular.skip (d := 7) (Service.Regular.resetAt k)
    (Call.minEmit k other) m v g mode)
  have next := skip.eqTrans (Service.Least.Routing.skipTwo (d := 6) _ _ _ _ _ mode)
  have six := next.eqTrans (miss (Permit.ticket k) (Permit.route 7 Block.roofTicket se)
    m v g (d := 6) (d' := 9) (by decide) mode)
  have seven := six.eqTrans (miss Block.roofTicket se m v g (d := 7) (d' := 9) (by decide) mode)
  have eight := seven.eqTrans (miss LocalPair.ticket sm m v g (d := 8) (d' := 9) (by decide) mode)
  have cmd := (eight.eqTrans (hit _ _ m v g mode)).eqTrans (Cutting.ticketEq _ _ _ _ _)
  let alt := LocalPair.routes k
  let update := switchAt 20 Thin.pop fallback
  let final₁ := switchAt 17 (Service.Regular.Initial.Resume.program k)
    (switchAt 4 (Service.Regular.Initial.choose Service.Regular.Initial.hold update) update)
  have start := (Proof.conjRight out).eqTrans (Service.Regular.route k (Call.minReply k alt)
    (Service.Regular.Refill.decider k final₁) _ _ _ _)
  have bypass := start.eqTrans (Service.Regular.skip (d := 7) Service.Regular.retain
    (Call.minReply k alt) (pair m v) u g mode)
  have go := bypass.eqTrans (Service.Least.Routing.skipTwo (d := 6) _ _ _ _ _ mode)
  let end₀ := Permit.route 9 Driver.hold (Driver.response k)
  let last := Permit.route 8 (LocalPair.replyCode k) end₀
  have r₆ := go.eqTrans (miss (Permit.Output.program k) (Permit.route 7 (GraphReply.replyCode k) last)
    (pair m v) u g (d := 6) (d' := 9) (by decide) mode)
  have r₇ := r₆.eqTrans (miss (GraphReply.replyCode k) last (pair m v) u g
    (d := 7) (d' := 9) (by decide) mode)
  have r₈ := r₇.eqTrans (miss (LocalPair.replyCode k) end₀ (pair m v) u g
    (d := 8) (d' := 9) (by decide) mode)
  have held := (r₈.eqTrans (hit _ _ _ _ _ mode)).eqTrans (Driver.holdEq _ _ _ _ _)
  have second := Proof.conjLeft (Controller.output held)
  exact .conjIntro (.conjIntro cmd (second.eqTrans ((tripCommand k rest _ _ _ _).eqTrans
    (tripEq k _ u g v args certs f log shelf origin)))) held

def commandsFor (j : Nat)
    (at₀ : Proof Δ (counterAt j init (LocalPair.sendLocal j (Driver.tailAt j rest))
      (LocalPair.respondLocal j fallback) scanner a i table log labels tape w shelf args certs f origin)) :
    Proof Δ (instructions j init (LocalPair.sendLocal j (Driver.tailAt j rest)) (LocalPair.respondLocal j fallback)
      a i args certs f) := by
  exact .conjLeft (dispatched j at₀)

def execute (j : Nat)
    (h : Proof Δ (awaiting .counter j init (LocalPair.sendLocal j (Driver.tailAt j rest))
      (LocalPair.respondLocal j fallback) scanner a i table log labels tape w shelf args vals certs f origin)) :
    Proof Δ (returned j init (LocalPair.sendLocal j (Driver.tailAt j rest)) (LocalPair.respondLocal j fallback)
      scanner a i table log labels tape w shelf args certs f origin) := by
  have at₀ := takeCounter h
  exact run at₀ (commandsFor j at₀)

def executeInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (awaiting .counter k init (LocalPair.sendLocal k (Driver.tailAt k rest)) (LocalPair.respondLocal k fallback) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (returned k init (LocalPair.sendLocal k (Driver.tailAt k rest)) (LocalPair.respondLocal k fallback) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (execute k (vals := .var 3) (.logical (.premise .zero)))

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
