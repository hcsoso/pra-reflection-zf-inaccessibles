import TimeTravelZF.CertificateSessionGraphItemGeometry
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
namespace GraphItems
open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt, subHolds → geoSub
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedPair renaming result → pairData
variable {v₁ v₂ : Term n}

def positive (k : Nat) (g v₀ v₂ table t z y h : Term n) :=
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let x := valueAt k N args certs F
  let w := receiverFrame (note (keyAt t)) x
  let j := pt (ProofTree.Context.resume (note (keyAt t))) .one
  let src := Generate.decode v₀
  let q := Series.handle k N src.log (debit src.board) j 1
  let dst := Generate.decode v₂
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  Loaded.valid k N table dst.log dst.board (snoc log z)
    (padLabels (padLabels labels 2) 2) (padLabels (padLabels tape 2) 2)
    (Env.extended false w q) (Exit.neg (form Callback.counter.source)) y h

def carried (k : Nat) (g v₀ v₂ table t z y h : Term n) :=
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let x := valueAt k N args certs F
  let c := Shelf.returnedTree k N args certs F
  let w := receiverFrame (note (keyAt t)) x
  let j := pt (ProofTree.Context.resume (note (keyAt t))) .one
  let src := Generate.decode v₀
  let q := Series.handle k N src.log (debit src.board) j 1
  let dst := Generate.decode v₂
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let it := boundItem w q ⟨y,h⟩
  takeR (Inaccessible.Induction.Provenance.Frozen.rowSpec ⟨.atom (.eq .zero .zero), []⟩ (.zero 3) k
    (rowArgs N dst.log dst.board .zero table (padLabels (padLabels labels 2) 2)
      (padLabels (padLabels tape 2) 2) (snoc log z) .zero w LocalPair.context
      (Service.Least.two it.value (rhs x)) (Service.Least.two it.cert (lhs c))))

def finish
    (kind : Proof Δ (.eq (sourceF (refAt (fst (keyAt t)))) (form Callback.graph.source)))
    (old : Proof Δ (itemOutput k g v₀ table t))
    (state : Proof Δ (secure k g v₀))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v₀).log .zero))
    (len : Proof Δ (.eq (size (snd (papers t))) (size (Generate.decode v₀).log)))
    (step : Proof Δ (pairData k g v₀ v₁ (pt (ProofTree.Context.resume (note (keyAt t))) .one)))
    (mid : Proof Δ (secure k g v₁))
    (live : Proof Δ (Inputs.inRange (Generate.decode v₁).log .zero))
    (sync : Proof Δ (.eq (size (padLabels (snd (papers t)) 2)) (size (Generate.decode v₁).log)))
    (last : Proof Δ (pairData k g v₁ v₂ .zero))
    (geo : Proof Δ (geometryAt k v₂))
    (alloc : Proof Δ (GraphReserve.allocated k (header g).budget v₀ v₁
      (ProofTree.Context.resume (note (keyAt t))) (lhs (valueAt k (header g).budget
        (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))))))
    (yes : Proof Δ (positive k g v₀ v₂ table t z y h)) :
    Proof Δ (carried k g v₀ v₂ table t z y h) := by
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let x := valueAt k N args certs F
  let c := Shelf.returnedTree k N args certs F
  let w := receiverFrame (note (keyAt t)) x
  let j := pt (ProofTree.Context.resume (note (keyAt t))) .one
  let src := Generate.decode v₀
  let q := Series.handle k N src.log (debit src.board) j 1
  let log := fst (papers t)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let key := keyAt t
  have own := ChallengeRead.ownerAt (Δ := Δ) .zero (Shelf.target args certs F) (Shelf.source key) x
    (Shelf.liveTree k N args certs F) .zero (Shelf.liveOwner k args certs F) F
  have neg := opponent (k := k) (w := ProofTree.Context.resume (note key)) (N := N) (table := table)
    (p := src.log) (b := src.board) (log := log) (labels := labels) (tape := tape)
    (x := x) (c := c) (ctx := savedCtx key) (xs := savedXs key)
    (cs := savedTrees (snd (snd (localData t))) key) kind own old
  have moved := move state pos len step (CollectionItems.singleton neg)
  have rows := move mid live sync last moved
  have data := Proof.conjRight alloc
  have pin := Proof.conjRight (Proof.conjRight data)
  have top := keepTop (w := w) (q := q) last geo (.conjLeft data)
  have edge := keepBelow last geo (.conjRight pin)
  have valid := certifyQ (r₀ := ⟨y,h⟩) (w := w) (.conjLeft top) (.conjRight top)
    edge (.conjLeft pin) yes
  exact CollectionItems.extend z rows valid

def law (k : Nat) (σ : Fin 9 → Term n) :=
  let g := σ 0
  let v₀ := σ 1
  let v₁ := σ 2
  let v₂ := σ 3
  let table := σ 4
  let t := σ 5
  let z := σ 6
  let y := σ 7
  let h := σ 8
  Formula.imp (.eq (sourceF (refAt (fst (keyAt t)))) (form Callback.graph.source))
    (.imp (itemOutput k g v₀ table t)
    (.imp (secure k g v₀)
    (.imp (Inputs.inRange (Generate.decode v₀).log .zero)
    (.imp (.eq (size (snd (papers t))) (size (Generate.decode v₀).log))
    (.imp (pairData k g v₀ v₁ (pt (ProofTree.Context.resume (note (keyAt t))) .one))
    (.imp (secure k g v₁)
    (.imp (Inputs.inRange (Generate.decode v₁).log .zero)
    (.imp (.eq (size (padLabels (snd (papers t)) 2)) (size (Generate.decode v₁).log))
    (.imp (pairData k g v₁ v₂ .zero)
    (.imp (geometryAt k v₂)
    (.imp (GraphReserve.allocated k (header g).budget v₀ v₁
      (ProofTree.Context.resume (note (keyAt t))) (lhs (valueAt k (header g).budget
        (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t)))))))
    (.imp (positive k g v₀ v₂ table t z y h)
      (carried k g v₀ v₂ table t z y h)))))))))))))

def proof (k : Nat) (σ : Fin 9 → Term n) : Proof [] (law k σ) := by
  repeat apply Proof.impIntro
  exact finish (k := k) (g := σ 0) (v₀ := σ 1) (v₁ := σ 2) (v₂ := σ 3)
    (table := σ 4) (t := σ 5) (z := σ 6) (y := σ 7) (h := σ 8)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end GraphItems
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
