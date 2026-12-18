import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplayResult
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

namespace Replay
namespace Call
open Collection.Service
variable {other alternate fallback : Program 3} {args vals certs origin : Term n}

open Ledger.Minimum.Gate (catalog)

def minEmit (k : Nat) (other : Program 3) :=
  Least.Routing.switch (Least.Routing.emitSelected k (Least.Search.program k catalog)) other

def minReply (k : Nat) (alternate : Program 3) :=
  Least.Routing.switch (Least.Routing.updateSelected k (Least.Search.program k catalog)) alternate

def requestAt (k : Nat) (other rest : Program 3) :=
  Least.Drawing.Route.Unified.send k (minEmit k other) rest

def responseAt (k : Nat) (alternate fallback : Program 3) :=
  Least.Drawing.Route.Unified.respond k (minReply k alternate) fallback

namespace Layout
def ticket (rest : Program 3) :=
  let tail := Least.Drawing.Opcode.choose (Least.Drawing.Route.Lookup.program Least.Drawing.Route.Unified.request Least.Drawing.Route.Unified.catalog) rest
  switchAt 17 Block.roofTicket (switchAt 4 (Regular.Initial.choose Regular.Initial.reset tail) tail)

def continuation (k : Nat) (fallback : Program 3) :=
  let tail := Least.Drawing.Opcode.choose (Least.Drawing.Route.Lookup.program
    (Least.Drawing.Route.Unified.responseAt k) Least.Drawing.Route.Unified.catalog) fallback
  switchAt 17 (Regular.Initial.Resume.program k) (switchAt 4 (Regular.Initial.choose Regular.Initial.hold tail) tail)

end Layout

def activeCall (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  reached k init (requestAt k other rest) (responseAt k alternate fallback) scanner
    a i table log labels w shelf args vals certs f origin

def continueMinimum
    (h : Proof Δ (activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 2))) :
    Proof Δ (Least.finished k catalog init (requestAt k other rest) (responseAt k alternate fallback)
      scanner a i table log labels shelf args certs f origin) :=
  Least.Routing.catalogStep (other := other) (alternate := alternate) (w := w)
    (rest := Regular.Refill.roof (Layout.ticket rest))
    (fallback := Regular.Refill.decider k (Layout.continuation k fallback))
    (.conjRight h) zero test

def regularMatch (routes : Proof Δ (Safe.routes N s labels t r))
    (test : Proof Δ (.eq (Service.mode t) .one)) :
    Proof Δ (Transfer.Dest.regular t r) := by
  refine Service.dispatch routes (fun _ => .logical (.premise .zero)) ?_ ?_ ?_ ?_
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 2 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 3 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 4 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))
  · intro h
    exact .absurd (.impElim (Anchor.distinct 1 5 (by decide)) ((PRA.under _ test.symmEq).eqTrans h))

def regularResult (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) :=
  let E := minEmit k other
  let D := minReply k alternate
  let T := Layout.ticket rest
  let C := Layout.continuation k fallback
  Formula.conj (Regular.Refill.restartAt k init E T D (Regular.Refill.decider k C)
    a i table log labels shelf args certs f)
    (Regular.Refill.afterCall k init E T D C scanner a i table log labels shelf args certs f origin)

def continueRegular
    (h : Proof Δ (activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) .one)) :
    Proof Δ (regularResult k init other rest alternate fallback scanner
      a i table log labels shelf args certs f origin) := by
  have out := Proof.conjRight h
  have ready := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight out))) zero)
  have reg := regularMatch (Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))) test
  have done := Regular.Refill.fire (k := k) (init := init) (other := minEmit k other)
    (rest := Layout.ticket rest) (alternate := minReply k alternate)
    (fallback := Layout.continuation k fallback) (scanner := scanner) (vals := vals) (w := w)
    (.conjLeft h) ready reg
  exact .conjRight (.conjRight done)

end Call
end Replay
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
