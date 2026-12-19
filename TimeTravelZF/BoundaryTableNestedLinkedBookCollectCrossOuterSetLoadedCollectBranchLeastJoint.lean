import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchLeastMarch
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

namespace Joint
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open Travel (snoc)
variable {ys zs : Term n}
def advanceLayer (A : Aux.F)
    (run : Proof Δ (LeastArchive.running k scanner A N table p b labels a w i log shelf ys zs))
    (old : Proof Δ (Numeric.LeastLeaf.Journal.layer k A N table p b labels tape w ctx xs cs i log shelf ys zs)) :
    let j := Term.unary .succ i
    Proof Δ (Numeric.LeastLeaf.Journal.layer k A N table p b labels tape w ctx xs cs j
      (Service.Least.Initial.nextLog k A N p b log w i ys) (snoc shelf zs)
      (snoc ys (Service.Least.Initial.nextValue k N p b w i ys))
      (Service.Least.Initial.nextTrees k A N p b log w i ys zs)) := by
  have archive₀ := Proof.conjLeft (Proof.conjLeft run)
  have both := Proof.conjRight (Proof.conjRight archive₀)
  have store := Proof.conjLeft both
  have rows := Proof.conjRight (Proof.conjRight run)
  have next := Numeric.LeastLeaf.Journal.nextPage i store (.conjRight both) (.conjLeft old)
  have past := Proof.conjRight next
  have pages := Numeric.LeastLeaf.Journal.saveAt A (.conjLeft store) (.conjRight past) (.conjRight (.conjRight old))
  have h := Proof.conjLeft (Proof.conjRight old)
  exact .conjIntro (Numeric.LeastLeaf.Journal.record _ zs next (Numeric.LeastLeaf.Journal.fund k A _ _ _ _ _ _ w i ys (.conjLeft past)) pages)
    (.conjIntro (Numeric.LeastLeaf.Journal.tick A rows h) (Numeric.LeastLeaf.Journal.tick A rows h))

def invariant (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs i t : Term n) :=
  Formula.conj (LeastArchive.onTuple k scanner A N table p b labels a w i t)
    (Numeric.LeastLeaf.Journal.packed k A N table p b labels tape w ctx xs cs i t)

def law (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs t i : Term n) :=
  Formula.imp (Service.Least.Drawing.basis k A N p b w)
    (.imp (invariant k scanner A N table p b labels tape a w ctx xs cs .zero t)
      (invariant k scanner A N table p b labels tape a w ctx xs cs i
        (Service.Least.Initial.Journal.run k A i t N p b w)))

theorem freeInv (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs i t : Term n) :
    QuantifierFree (invariant k scanner A N table p b labels tape a w ctx xs cs i t) :=
  .conj (LeastArchive.runningFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (.conj (Numeric.LeastLeaf.Journal.assetsFree _ _ _ _ _ _ _ _ _ _ _ _ _)
      (.conj (Numeric.LeastLeaf.Journal.checkedFree _ _ _ _ _ _ _ _) (Numeric.LeastLeaf.Journal.checkedFree _ _ _ _ _ _ _ _)))

theorem freeLaw (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs t i : Term n) :
    QuantifierFree (law k scanner A N table p b labels tape a w ctx xs cs t i) :=
  .imp (.conj (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (freeInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (freeInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

set_option maxHeartbeats 3500000 in
theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs t i : Term n) :
    (law k scanner A N table p b labels tape a w ctx xs cs t i).subst σ =
      law k scanner A (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (labels.subst σ)
        (tape.subst σ) (a.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ)
        (t.subst σ) (i.subst σ) := by
  simp only [law,Service.Least.Drawing.basis,Prefix.Check.stateSubst,Command.pointer,controls,
    Env.live,Env.obj,Env.peak,Internal.lower,required,Minimum.goal,invariant,
    LeastArchive.onTuple,LeastArchive.substRunning,Numeric.LeastLeaf.Journal.packed,Numeric.LeastLeaf.Journal.layer,Numeric.LeastLeaf.Journal.substAssets,
    RowBatch.blanks,Labels.blanks,bookAt,tokens,proofsAt,Service.Least.Initial.Iterate.values,
    Service.Least.Initial.Iterate.trees,Service.Least.Initial.Journal.substRun,
    Vault.checked,Vault.aligned,Vault.params,Left.ReserveCheck.rows,Check.rows,
    Parametric.Checked.checks,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    Context.base,ProofTree.config,snapshot,Supply.archive,Prefix.Check.paged,Prefix.Check.body,
    Prefix.Check.entries,parts,controls,width,Service.Least.Initial.pivotAt,
    Service.Least.Initial.pagesAfter,Series.Dynamic.pagesAt,Series.Dynamic.boardAt,
    Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,
    Minimum.frame,Env.extended,Minimum.contextAt,Minimum.receiver,Minimum.parameters,Minimum.rest,
    Travel.mapped,Grid.indices,Exit.neg,TreeScan.push,tagTerm,Term.numeral,val,size,pair,fst,snd,tl,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def initial (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs t : Term n) :
    Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t .zero) := by
  let Φ := Service.Least.Drawing.basis k A N p b w
  let Ψ := invariant k scanner A N table p b labels tape a w ctx xs cs .zero t
  have h : Proof (Ψ :: Φ :: Δ) Ψ := .logical (.premise .zero)
  have eq := Service.Least.Initial.Journal.zero (Δ := Ψ :: Φ :: Δ) k A t N p b w
  have el := mapOne .leftCode (mapOne .leftCode eq)
  have es := mapOne .rightCode eq
  have ex := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode eq))
  have ec := mapOne .rightCode (mapOne .rightCode (mapOne .leftCode eq))
  exact .impIntro (.impIntro (.conjIntro
    (LeastArchive.transfer el es ex ec (.conjLeft h))
    (Numeric.LeastLeaf.Journal.transfer el es ex ec (.conjRight h))))

def step {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (ih : Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t i)) :
    Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t (.unary .succ i)) := by
  let Φ := Service.Least.Drawing.basis k A N p b w
  let Ψ := invariant k scanner A N table p b labels tape a w ctx xs cs .zero t
  have h : Proof (Ψ :: Φ :: Δ) Φ := .logical (.premise (.succ .zero))
  have old := Proof.impElim (Proof.impElim (PRA.under Ψ (PRA.under Φ ih)) h) (.logical (.premise .zero))
  have eq := Service.Least.Initial.Journal.step (Δ := Ψ :: Φ :: Δ) k A i t N p b w
  have run := Proof.conjLeft old
  exact .impIntro (.impIntro (.conjIntro
    (LeastArchive.assemble eq (LeastArchive.tick member h run))
    (Numeric.LeastLeaf.Journal.assemble eq (advanceLayer A run (.conjRight old)))))

def inductionProof (k : Nat) (scanner : Program 3) {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (N table p b labels tape a w ctx xs cs t i : Term n) :
    Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t i) := by
  let Φ := law k scanner A (rise N) (rise table) (rise p) (rise b) (rise labels) (rise tape)
    (rise a) (rise w) (rise ctx) (rise xs) (rise cs) (rise t) (.var 0)
  have all : Proof Δ (.all Φ) := by
    refine .induction Φ (freeLaw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [Φ,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step member (.logical (.premise .zero)))
  simpa only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def build {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (i : Term n)
    (old : Proof Δ (LeastArchive.archiveState k scanner N table p b labels a log shelf))
    (h : Proof Δ (Service.Least.Initial.seedInput k A N table p b log w d c))
    (safe : Proof Δ (Numeric.LeastLeaf.Journal.assets k N table p b log shelf labels tape w ctx xs cs))
    (allow : Proof Δ (Refill.allowed k (Cert.pointer c))) :
    let t := Service.Least.Initial.Journal.run k A i (Service.Least.Drawing.seed A log shelf w d c) N p b w
    Proof Δ (invariant k scanner A N table p b labels tape a w ctx xs cs i t) := by
  have id := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft safe))
  have e := Proof.conjRight h
  have budget := Proof.conjLeft (Proof.conjRight (Proof.conjRight e))
  have base : Proof Δ (Service.Least.Drawing.basis k A N p b w) :=
    .conjIntro id (.conjIntro (.conjLeft h) (.conjIntro (.conjLeft e) budget))
  have books := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have law₀ := inductionProof (Δ := Δ) k scanner member N table p b labels tape a w ctx xs cs
    (Service.Least.Drawing.seed A log shelf w d c) i
  exact .impElim (.impElim law₀ base)
    (.conjIntro (LeastArchive.assemble (.refl _) (LeastArchive.beginRun A id old h))
      (Numeric.LeastLeaf.Journal.beginRun A (.conjLeft books) (.conjRight books) safe allow d))


end Joint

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
