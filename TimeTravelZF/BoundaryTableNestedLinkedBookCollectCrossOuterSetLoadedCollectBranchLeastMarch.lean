import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchLeastArchive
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

namespace LeastArchive
open Service.Least
open Ledger Path.Retain Reindex
open Service.Least.Drawing (basis stack stashAt appendRecords)
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

open Ledger.Minimum (savedFrame question)

/-- At offset i the current board already contains the next key. Its
marker will save this board. The stack has the receiver and i denials. -/
def archiveState (k : Nat) (scanner : Program 3) (N table p b labels a log shelf : Term n) :=
  Formula.conj (retained k N table p b labels log shelf)
    (.conj (SourceLog.holds k scanner a log) (Deep.Saved.valid log shelf))

def running (k : Nat) (scanner : Program 3) (A : Aux.F) (N table p b labels a w i log shelf xs cs : Term n) :=
  let q := Series.Dynamic.pagesAt k N p b i
  let u := Initial.pivotAt k N p b i
  Formula.conj (archiveState k scanner N table q u (Labels.blanks labels (.unary .succ i)) a log shelf)
    (stack k A N table q u log w i xs cs)

def beginRun (A : Aux.F) (id : Proof Δ (Identity.state k p b))
    (old : Proof Δ (archiveState k scanner N table p b labels a log shelf))
    (h : Proof Δ (Initial.seedInput k A N table p b log w d c)) :
    Proof Δ (running k scanner A N table p b labels a w .zero log shelf
      (TreeScan.push d .zero) (Initial.rootTrees A w d c)) := by
  have f := Proof.conjRight (Proof.conjRight h)
  have base := Initial.start A .zero (Proof.conjRight (Proof.conjRight f))
  have rows := Initial.carryRoof .zero (Series.Dynamic.initialPages k N p b)
    (Series.Dynamic.initialBoard k N p b) base
  exact .conjIntro (.conjIntro (first id (.conjLeft old)) (.conjRight old))
    (.conjIntro (.conjLeft f) rows)

def saveAt {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (budget : Proof Δ (Internal.lower N (required (Minimum.goal A))))
    (rows : Proof Δ (Shelf.valid k N table (Series.Dynamic.pagesAt k N p b i) (Initial.pivotAt k N p b i)
      log (size log) (Minimum.frame w i) (Minimum.contextAt A i) xs cs))
    (prior : Proof Δ (archiveState k scanner N table (Initial.pagesAfter k N p b i)
      (Initial.boardAfter k N p b i) labels a log shelf)) :
    Proof Δ (archiveState k scanner N table (Initial.pagesAfter k N p b i) (Initial.boardAfter k N p b i)
      labels a (Initial.nextLog k A N p b log w i xs) (Travel.snoc shelf cs)) := by
  have h := Proof.conjLeft prior
  have safe := Proof.conjRight h
  have both := Proof.conjRight safe
  have source := Proof.conjRight prior
  have keep := stashAt A (.conjIntro (.conjLeft both) (.conjIntro (.conjRight both) (.conjRight source))) rows
  exact .conjIntro (.conjIntro (.conjLeft h) (.conjIntro
    (appendSafe member _ _ _ _ _ w i xs (.conjLeft safe) budget)
    (.conjIntro (.conjLeft keep) (.conjLeft (.conjRight keep)))))
    (.conjIntro (Drawing.appendRecords k A N p b w i xs (.conjLeft source)) (.conjRight (.conjRight keep)))

def tick {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (base : Proof Δ (basis k A N p b w))
    (old : Proof Δ (running k scanner A N table p b labels a w i log shelf xs cs)) :
    Proof Δ (running k scanner A N table p b labels a w (.unary .succ i)
      (Initial.nextLog k A N p b log w i xs) (Travel.snoc shelf cs)
      (Travel.snoc xs (Initial.nextValue k N p b w i xs)) (Initial.nextTrees k A N p b log w i xs cs)) := by
  have input := Proof.conjLeft old
  have ctx := Proof.conjRight old
  have live := Proof.conjRight base
  have budget := Proof.conjRight (Proof.conjRight live)
  have kept := LeastArchive.step (i := i) (N := N) (labels := labels) (Proof.conjLeft base) (Proof.conjLeft input)
  have saved := saveAt member budget (Proof.conjRight ctx)
    (.conjIntro kept (.conjRight input))
  have rows := Initial.carryRoof .one (Series.Dynamic.nextPages k N p b i)
    (Series.Dynamic.nextBoard k N p b i) (Proof.conjRight ctx)
  have request : Proof Δ (Initial.stackInput k A N table p b log w i i xs cs) :=
    .conjIntro (.conjLeft live) (.conjIntro (.conjLeft (.conjRight live))
      (.conjIntro (.conjLeft ctx) (.conjIntro budget rows)))
  have formed := Initial.atOffset A .zero request
  have next := Proof.conjLeft (Proof.conjRight (Proof.conjRight formed))
  have h := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame (.unary .succ i) w)))
  have z := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (savedFrame i w)))
  have scope := (mapTwo DiagonalRead.widthTest (mapOne Lists.size (h.eqTrans z.symmEq))
    (.refl (question A))).eqTrans (Proof.conjLeft ctx)
  exact .conjIntro saved (.conjIntro scope next)


open Initial.Journal (pack bookAt tokens proofsAt)

theorem runningFree (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels a w i log shelf xs cs : Term n) :
    QuantifierFree (running k scanner A N table p b labels a w i log shelf xs cs) :=
  .conj (.conj (free _ _ _ _ _ _ _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

set_option maxHeartbeats 1500000 in
theorem substRunning {m : Nat} (σ : Fin n → Term m) (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels a w i log shelf xs cs : Term n) :
    (running k scanner A N table p b labels a w i log shelf xs cs).subst σ =
      running k scanner A (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (labels.subst σ) (a.subst σ) (w.subst σ) (i.subst σ) (log.subst σ) (shelf.subst σ) (xs.subst σ) (cs.subst σ) := by
  simp only [running,archiveState,retained,secured,security,Permit.valid,PageTest.holds,Transfer.Dest.sites,SetLog.valid,
    Store.holds,Book.holds,Store.params,SourceLog.holds,Deep.Saved.valid,Entries.allAt,stack,
    Env.obj,Env.nums,Env.packed,Minimum.savedFrame,DiagonalRead.accepts,Minimum.question,
    Shelf.valid,Parametric.Checked.checks,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    Context.base,ProofTree.config,Nested.world,snapshot,Supply.archive,Prefix.Check.paged,Prefix.Check.body,
    Prefix.Check.entries,parts,controls,width,Labels.blanks,Initial.pivotAt,Series.Dynamic.pagesAt,
    Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,
    Minimum.frame,Env.extended,Minimum.contextAt,Minimum.receiver,Minimum.parameters,Minimum.rest,
    Travel.mapped,Grid.indices,Exit.neg,TreeScan.push,tagTerm,Term.numeral,val,size,pair,fst,snd,tl,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def entryArgs (N table p b labels a w i log shelf xs cs : Term n) : Fin 12 → Term n :=
  (Fin.cases log (Fin.cases shelf (Fin.cases xs (Fin.cases cs (Fin.cases N (Fin.cases table (Fin.cases p (Fin.cases b (Fin.cases labels (Fin.cases a (Fin.cases w (Fin.cases i Fin.elim0))))))))))))

def entrySchema (k : Nat) (scanner : Program 3) (A : Aux.F) : Formula 12 :=
  running k scanner A (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 0) (.var 1) (.var 2) (.var 3)

theorem instantiate (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels a w i log shelf xs cs : Term n) :
    (entrySchema k scanner A).subst (entryArgs N table p b labels a w i log shelf xs cs) =
      running k scanner A N table p b labels a w i log shelf xs cs := by
  unfold entrySchema
  rw [substRunning]
  rfl

def onTuple (k : Nat) (scanner : Program 3) (A : Aux.F) (N table p b labels a w i t : Term n) :=
  running k scanner A N table p b labels a w i (bookAt t) (snd t) (tokens t) (proofsAt t)

def transfer {A : Aux.F} (el : Proof Δ (.eq (bookAt t) log)) (es : Proof Δ (.eq (snd t) shelf))
    (ex : Proof Δ (.eq (tokens t) xs)) (ec : Proof Δ (.eq (proofsAt t) cs))
    (old : Proof Δ (running k scanner A N table p b labels a w i log shelf xs cs)) :
    Proof Δ (onTuple k scanner A N table p b labels a w i t) := by
  unfold onTuple
  rw [← instantiate] at old ⊢
  refine Annotation.transport (A := entrySchema k scanner A) (σ := entryArgs N table p b labels a w i log shelf xs cs)
    (runningFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ old
  exact Annotation.consEq el.symmEq (Annotation.consEq es.symmEq
    (Annotation.consEq ex.symmEq (Annotation.consEq ec.symmEq (fun _ => .refl _))))

def assemble {A : Aux.F} (eq : Proof Δ (.eq t (Initial.Journal.pack log shelf xs cs)))
    (old : Proof Δ (running k scanner A N table p b labels a w i log shelf xs cs)) :
    Proof Δ (onTuple k scanner A N table p b labels a w i t) :=
  transfer (Annotation.head (Annotation.head eq)) (Annotation.tail eq)
    (Annotation.head (Annotation.tail (Annotation.head eq)))
    (Annotation.tail (Annotation.tail (Annotation.head eq))) old


end LeastArchive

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
