import TimeTravelZF.CertificateSessionCounterItemBase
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
set_option pp.maxSteps 10000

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
open Path.Retain


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (rows subRows subL subR rowSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Inaccessible.Induction.Provenance.Frozen (rowArgs)
open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
namespace CounterItems
open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt, subHolds → geoSub
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedPair renaming result → pairData
variable {v₁ v₂ : Term n}

open CounterReturn

def rowsAt (k : Nat) (g v s table t : Term n) :=
  let N := (header g).budget
  let src := Generate.decode v
  let dst := Generate.decode s
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let x := valueAt k N args certs F
  let c := Shelf.returnedTree k N args certs F
  let w := ProofTree.Context.resume (note (keyAt t))
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let y := recipient k src.board w (pointX x)
  takeR (Inaccessible.Induction.Provenance.Frozen.rowSpec ⟨.atom (.eq .zero .zero), []⟩ (.zero 3) k
    (rowArgs N dst.log dst.board .zero table (snoc labels .zero)
      (snoc tape .zero) log .zero y CounterReturn.context
      (CounterReturn.valuesAt k N src.log src.board w x c)
      (CounterReturn.certsAt k N src.log src.board w x c)))

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let N := (header g).budget
  let src := Generate.decode v
  let dst := Generate.decode s
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let x := valueAt k N args certs F
  let c := Shelf.returnedTree k N args certs F
  let w := ProofTree.Context.resume (note (keyAt t))
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  Formula.imp (.eq (sourceF (refAt (fst (keyAt t)))) (form Callback.counter.source))
    (.imp (itemOutput k g v table t)
    (.imp (Internal.lower N (.unary .succ (required (form (.neg (rawAnswer 0 1 2))))))
      (.conj (projected k N table src.log src.board log labels tape w x c)
      (.conj (Internal.lower (Merge.cap (travelData k N src.log src.board w)) (required CounterReturn.negative))
        (.imp (CounterReturn.both k N table src.log src.board log labels tape w x c dst.log dst.board)
          (rowsAt k g v s table t))))))

def proof (k : Nat) (σ : Fin 5 → Term n) : Proof [] (law k σ) := by
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let N := (header g).budget
  let src := Generate.decode v
  let dst := Generate.decode s
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let x := valueAt k N args certs F
  let c := Shelf.returnedTree k N args certs F
  let w := ProofTree.Context.resume (note (keyAt t))
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let key := keyAt t
  refine .impIntro (.impIntro (.impIntro (.conjIntro ?_ (.conjIntro ?_ (.impIntro ?_)))))
  · exact head (k := k) (w := w) (N := N) (table := table)
      (p := src.log) (b := src.board) (log := log) (labels := labels)
      (tape := tape) (x := x) (c := c) (ctx := savedCtx key) (xs := savedXs key)
      (cs := savedTrees (snd (snd (localData t))) key)
      (.logical (.premise (.succ (.succ .zero))))
      (ChallengeRead.ownerAt .zero (Shelf.target args certs F) (Shelf.source key) x
        (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F)
      (.logical (.premise (.succ .zero)))
  · exact funds k N src.log src.board w (.logical (.premise .zero))
  · let P := CounterReturn.both k N table src.log src.board log labels tape w x c dst.log dst.board
    exact prepend (CollectionItems.singleton (.conjRight (show Proof _ P from .logical (.premise .zero))))
      (.conjLeft (show Proof _ P from .logical (.premise .zero)))

end CounterItems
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
