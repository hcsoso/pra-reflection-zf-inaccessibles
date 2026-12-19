import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnQueue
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

def emitCode (k : Nat) (rest : Program 3) :=
  LocalPair.sendLocal k (Driver.tailAt k rest)

def updateCode (k : Nat) (fallback : Program 3) :=
  LocalPair.respondLocal k (CounterReturn.Next.resumeAt k fallback)

def policyAt (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  Block.policyAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))

def ready (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let run := Service.emitAt k (emitCode k rest)
  let back := Service.update k (updateCode k fallback)
  Formula.conj (packedRows k init run back scanner a i table log labels tape w shelf args vals certs)
    (.conj (pagesAt k init (emitCode k rest) (updateCode k fallback) a i log)
    (.conj (Internal.lower (Batch.Mixed.now k pol g i).grade .one)
    (.conj (mem args (Exit.neg f)) (.conj (mem args f)
      (supplied k init (emitCode k rest) (updateCode k fallback) g i (Synthesis.request args certs f log shelf origin))))))

inductive Case
  | roof
  | collection
  | graph
  | counter

def Case.mode : Case → Nat
  | .roof => 6
  | .collection => 7
  | .graph => 8
  | .counter => 9

def waitingOn (d₀ : Case) (args certs f : Term n) :=
  let t := note (selectedKey args certs f)
  Formula.conj (.eq (Annotation.left t) .zero)
    (.eq (Service.mode t) (.numeral d₀.mode))

structure Output (n : Nat) where
  time : Term n
  journal : Term n
  labels : Term n
  tape : Term n
  frame : Term n
  shelf : Term n
  target : Term n
  values : Term n
  proofs : Term n

def Output.valid (r : Output n) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a table origin : Term n) :=
  ready k init rest fallback scanner a r.time table r.journal r.labels r.tape r.frame r.shelf
    (Service.Least.two r.target (Exit.neg r.target)) r.values r.proofs r.target origin

def successor (d₀ : Case) (k : Nat) (init : Program 1) (rest fallback : Program 3)
    (a i log labels tape shelf args certs f : Term n) : Output n :=
  let pol := policyAt k init rest fallback
  let g := SourceBudget.input k a
  let N := (header g).budget
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k pol g m
  let t := note (selectedKey args certs f)
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame t x
  let u := ProofTree.Context.resume t
  match d₀ with
  | .roof =>
    let y := width k src.board
    ⟨Ordinary.bump 2 i, log, padLabels labels 1, padLabels tape 1, v, shelf,
      goalAt, nextVals v y x, nextCerts v y c⟩
  | .collection =>
    let z := frameAt k N args certs f
    ⟨Ordinary.bump 2 i, GraphReply.journal k N log z src, padLabels labels 2, padLabels tape 2,
      z, snoc shelf .zero, GraphReply.goal, GraphReply.valuesAt k N log z x src,
      GraphReply.certsAt k N log z c src⟩
  | .graph =>
    let q := LocalPair.upper k pol g m (pt u .one)
    let z := Env.extended false v q
    let mid := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
    ⟨Ordinary.bump 3 i, LocalPair.journal k N log z mid, padLabels (padLabels labels 2) 2,
      padLabels (padLabels tape 2) 2, v, snoc shelf .zero, LocalPair.goal,
      LocalPair.valuesAt k N log v q x mid, LocalPair.certsAt k N log v q c mid⟩
  | .counter =>
    ⟨Ordinary.bump 3 i, log, snoc labels .zero, snoc tape .zero,
      CounterReturn.recipient k src.board u (pointX x), shelf, form (rawAnswer 0 1 2),
      CounterReturn.valuesAt k N src.log src.board u x c,
      CounterReturn.certsAt k N src.log src.board u x c⟩

def finish {r : Output n}
    (rows : Proof Δ (packedRows k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))
      scanner a r.time table r.journal r.labels r.tape r.frame r.shelf
      (Service.Least.two r.target (Exit.neg r.target)) r.values r.proofs))
    (pages : Proof Δ (pagesAt k init (emitCode k rest) (updateCode k fallback) a r.time r.journal))
    (grade : Proof Δ (Internal.lower (Batch.Mixed.now k (policyAt k init rest fallback)
      (SourceBudget.input k a) r.time).grade .one))
    (queue : Proof Δ (.eq (Block.queued k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))
      (SourceBudget.input k a) r.time)
      (Synthesis.request (Service.Least.two r.target (Exit.neg r.target)) r.proofs r.target r.journal r.shelf origin))) :
    Proof Δ (r.valid k init rest fallback scanner a table origin) :=
  .conjIntro rows (.conjIntro pages (.conjIntro grade
    (.conjIntro (memTail _ (memHead _ _)) (.conjIntro (memHead _ _) (queuedDirect queue)))))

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
