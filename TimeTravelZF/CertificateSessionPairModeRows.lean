import TimeTravelZF.CertificateSessionPairModeMove
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLegacyPair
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

def tapeAt (k : Nat) (g v t : Term n) :=
  let src := Generate.decode v
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let z := keyAt t
  let F := bodyOf (Annotation.frame (note z))
  Ticket.pairTape k N src.log (debit src.board) (fst (localData t)) (ProofTree.Context.resume (note z))
    (valueAt k N args certs f) (Shelf.returnedTree k N args certs f) F

def rightRows (k : Nat) (g v s table t : Term n) :=
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let z := keyAt t
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let w := ProofTree.Context.resume (note z)
  let m := pairProof k N src.log (debit src.board) (lhs x) (Facts.pt w .zero)
    (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let y := Env.extended false w (lhs x)
  let labels := newLabels (snd (papers t))
  let tape := tapeAt k g v t
  let log := fst (papers t)
  Formula.conj (fundedPages k labels tape N dst.log table log)
    (ArithmeticSeed.rows k N table dst.log dst.board log labels tape y
      (Service.Least.two literalCode (Exit.neg literalCode))
      (Service.Least.two m (rhs (rhs (rhs x))))
      (Service.Least.two (Depth.atom y literalCode m) (rhs (rhs (lhs c)))))

def finishRight
    (matched : Proof Δ (result true k g v t))
    (items : Proof Δ (itemOutput k g v table t))
    (funds : Proof Δ (fundedPages k (snd (papers t)) (fst (localData t))
      (header g).budget (Generate.decode v).log table (fst (papers t))))
    (state : Proof Δ (secure k g v))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (pages : Proof Δ (.eq (Generate.decode s).log (Series.logAt k (header g).budget
      (Generate.decode v).log (debit (Generate.decode v).board) .zero 2)))
    (board : Proof Δ (.eq (Generate.decode s).board (Series.body k (header g).budget
      (Generate.decode v).log (debit (Generate.decode v).board) .zero 2))) :
    Proof Δ (rightRows k g v s table t) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let f := fst (snd (snd (clauses t)))
  let z := keyAt t
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let w := ProofTree.Context.resume (note z)
  let F := bodyOf (Annotation.frame (note z))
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
  have checks := Proof.conjRight vault
  have left := Left.ReserveCheck.Issue.publish (z := z) (x := x) (c := c)
    (snapshot k dst.log dst.board) safe
    (Parametric.relabel own (.refl _) (.refl _) (.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjLeft checks)))))
    (.conjLeft (.conjRight (.conjRight funds)))
  have right := Check.Issue.publish (z := z) (x := x) (c := c)
    (snapshot k dst.log dst.board) safe
    (Parametric.relabel own (.refl _) (.refl _) (.conjLeft (Parametric.Checked.take (Minimum.Reply.front (Proof.conjRight checks)))))
    (.conjRight (.conjRight (.conjRight funds)))
  have bank := Proof.conjLeft (Proof.conjRight funds)
  have len := Proof.conjLeft funds
  have sync := Proof.conjLeft bank
  have keep := Proof.conjLeft (Proof.conjRight bank)
  have mark := Proof.conjRight (Proof.conjRight bank)
  have start : Proof Δ (Bank.incoming k labels tape N src.log src.board table log z x c) :=
    .conjIntro len (.conjIntro sync (.conjIntro keep (.conjIntro mark
      (.conjIntro safe (.conjIntro point (.conjIntro tree head))))))
  have old : Proof Δ (Ticket.incoming k labels tape N src.log src.board table log z x c) :=
    .conjIntro len (.conjIntro sync (.conjIntro (Bank.weaken keep) (.conjIntro mark
      (.conjIntro safe (.conjIntro point (.conjIntro tree (Weaken.extract (.conjLeft tree) head)))))))
  have packed := Bank.prepare start
  have ready := Ticket.prepare old
  have renewed := SetCalls.renewedAt (key := Exit.key (Annotation.frame (note z)))
    (xs := argsOf (Annotation.frame (note z))) (F := F) (w := w) (x := x) (c := c)
    pages board (.conjIntro len (.conjIntro sync
      (.conjIntro pos (.conjIntro (.conjRight state) (.conjRight (.conjRight packed))))))
  have done := Ticket.resumeAt (key := Exit.key (Annotation.frame (note z)))
    (xs := argsOf (Annotation.frame (note z))) (F := F) (w := w) (x := x) (c := c)
    pages board (.conjIntro len (.conjIntro sync
      (.conjIntro pos (.conjIntro (.conjRight state) (.conjRight (.conjRight ready))))))
  have next := Proof.conjLeft renewed
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight done))))
  exact .conjIntro (.conjIntro (.conjLeft done)
    (.conjIntro (.conjIntro (.conjLeft next) (.conjIntro (.conjLeft (.conjRight next))
      (.conjLeft (.conjRight (.conjRight next))))) (.conjIntro (.conjRight left) (.conjRight right))))
    (.conjIntro (.conjLeft rows) (.conjIntro (.conjLeft (.conjRight rows))
      (.conjIntro (.conjRight (.conjRight rows)) (.conjIntro (.conjRight renewed)
        (.conjIntro (.conjLeft left) (.conjLeft right))))))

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
