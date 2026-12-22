import TimeTravelZF.CertificateSessionPairLeftMove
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
namespace PairMode
open Support.Check.Scope (bodyOf argsOf)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Arithmetic.Certificate.Parameter


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → leftTrip


open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairLeft renaming resultAt → leftResult

def leftRows (k : Nat) (g v s table t : Term n) :=
  let src := Generate.decode v
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let z := keyAt t
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  takeR (itemRows k g s table t (Left.positiveEnv x) (Left.formulas z)
    (Left.arguments k src z x c) (Left.proofs k src z x c))

def finishLeft
    (matched : Proof Δ (result false k g v t))
    (items : Proof Δ (itemOutput k g v table t))
    (funds : Proof Δ (fundedPages k (snd (papers t)) (fst (localData t))
      (header g).budget (Generate.decode v).log table (fst (papers t))))
    (state : Proof Δ (secure k g v))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (diag : Proof Δ (MixedDiagonal.atBoard k (Generate.decode v)))
    (step : Proof Δ (leftResult k v s (keyAt t)
      (valueAt k (header g).budget (fst (fst (clauses t))) (fst (snd (clauses t)))
        (fst (snd (snd (clauses t))))))) :
    Proof Δ (leftRows k g v s table t) := by
  let dst := Generate.decode s
  let src := Generate.decode v
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let z := keyAt t
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let labels := snd (papers t)
  let tape := fst (localData t)
  let log := fst (papers t)
  have safe := Proof.conjLeft matched
  have point := Proof.conjRight matched
  have own := ChallengeRead.ownerAt (Δ := Δ) .zero (Shelf.target args certs f) (Shelf.source z) x
    (Shelf.liveTree k N args certs f) .zero (Shelf.liveOwner k args certs f) f
  have tree := ChallengeRead.headCertified (k := k) (N := N) (table := table) (p := src.log) (b := src.board)
      (log := log) (labels := labels) (tape := tape) (w := Shelf.target args certs f) (f := Shelf.source z)
      (ctx := savedCtx z) (x := x) (xs := savedXs z) (c := c) (cs := savedTrees (snd (snd (localData t))) z)
      items own
  have vault := Proof.conjRight (Proof.conjRight (Proof.conjRight items))
  have head := (Vault.testEq _ _ _ _ _ _ _).symmEq.eqTrans (Minimum.Reply.front (Proof.conjLeft vault))
  have ids := Proof.conjRight state
  have eq : Proof Δ (.eq (fst (snapshot k src.log src.board)) (Supply.archive k src.log)) :=
    pairFields.left _ _
  have checked : Proof Δ (Color.Checked.state (snapshot k src.log src.board)) :=
    .conjIntro (.conjIntro (Projection.board eq pos (pairFields.right _ _) (.conjLeft ids))
      (Projection.archived eq pos (.conjRight ids))) diag
  have bank := Proof.conjLeft (Proof.conjRight funds)
  have keep := Proof.conjLeft (Proof.conjRight bank)
  have sync := Proof.conjRight (Proof.conjRight bank)
  have bank := Left.openAt (z := z) keep sync checked safe point tree head
  have pages := Proof.conjLeft step
  have board := Proof.conjLeft (Proof.conjRight step)
  have info := Left.unpack (src := src) (z := z) (x := x) (c := c) bank
  have cmp := Left.align (src := src) safe point bank
  have fuel := Left.paid (src := src) x safe point
  have moved := Left.moveDenial (src := src) (dst := dst) (z := z) (x := x) (c := c) pages board fuel bank
  have neg := Left.rebuildAt (src := src) (dst := dst) (z := z) (x := x) (c := c) labels pages board cmp moved
  have yes := Left.positive (src := src) (dst := dst) (z := z) (x := x) pages board
    (Proof.conjLeft funds) pos ids (Proof.conjRight info)
  have no := Left.retarget (src := src) (dst := dst) (z := z) (x := x) (c := c) (Proof.conjLeft info) neg
  have checks := Proof.conjRight vault
  have oldL := Parametric.relabel own (.refl _) (.refl _)
    (.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjLeft checks))))
  have oldR := Parametric.relabel own (.refl _) (.refl _)
    (.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjRight checks))))
  have yes0 := Left.ReserveCheck.restoreSaved (src := src) (dst := dst) (z := z) (x := x) (c := c)
    pages board bank (Proof.conjLeft (Proof.conjRight (Proof.conjRight funds)))
  have no0 := Left.ReserveCheck.restoreDenial (src := src) (dst := dst) (z := z) (x := x) (c := c)
    pages board cmp (.conjLeft info) (Left.ReserveCheck.insideLeft (z := z) safe oldL)
  have yes1 := Check.restoreSaved (src := src) (dst := dst) (z := z) (x := x) (c := c)
    pages board bank (Proof.conjRight (Proof.conjRight (Proof.conjRight funds)))
  have no1 := Check.restoreDenial (src := src) (dst := dst) (z := z) (x := x) (c := c)
    pages board cmp (.conjLeft info) (Check.insideLeft (z := z) safe oldR)
  have both := Service.Least.clashRows (.conjLeft yes) no
  refine .conjIntro (.conjLeft both) (.conjIntro (.conjLeft (.conjRight both))
    (.conjIntro (.conjRight (.conjRight both)) (.conjIntro ?_ (.conjIntro ?_ ?_))))
  · exact Vault.add (Vault.add (Inputs.initial _ _)
      (Mobile.negative (Links.formulaEq (.refl _)) (.conjLeft no))) (.conjRight yes)
  · exact Left.ReserveCheck.insert (Left.ReserveCheck.insert (Left.ReserveCheck.empty _ _) no0) yes0
  · exact Check.insert (Check.insert (Check.empty k _ _) no1) yes1

end PairMode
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
