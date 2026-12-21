import TimeTravelZF.CertificateSessionSetNegative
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


namespace SetArrival
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.LinkCall renaming resultAt → callResult

def landed (k : Nat) (g r s z : Term n) :=
  Formula.conj (secure k g s) (callResult k g r s (keyDot (note z)) (markDot (note z))
    (Shelf.saved z) (Annotation.origin (note z)) (levelAt z) (Shelf.first z)
    (Shelf.second z) (amountAt z) (historyA z) (historyB z))

def report (k : Nat) (g s table w L shelf z f : Term n) :=
  let dst := Generate.decode s
  Formula.conj (.imp (Selected.sourceLimits (note z))
    (.imp (nonzeroTerm (Annotation.left (note z))) (Selected.branchLimits k table (note z) dst)))
    (.imp (Links.pointsTo L (Travel.size L) (Shelf.source z) (note z) (refAt (fst z)))
      (.imp (Shelf.stored k (header g).budget table dst.log L shelf z)
        (.conj (Selected.matchAt k w f z dst)
          (Selected.contextAt k (header g).budget table L shelf z dst))))

def arrive (L shelf : Term n)
    (neg : Proof Δ (SetNegative.negative k g r table log w ctx xs cs f))
    (run : Proof Δ (landed k g r s (selectedKey ctx cs f))) :
    Proof Δ (report k g s table w L shelf (selectedKey ctx cs f) f) := by
  let z := selectedKey ctx cs f
  have raw := Nested.denial (Proof.conjLeft neg)
  refine .conjIntro (.impIntro (.impIntro ?_)) (.impIntro (.impIntro ?_))
  · exact Selected.ordinaryRows (beforeRow := Generate.decode r) (afterRow := Generate.decode s)
      (g := g) (z := z) (PRA.under _ (PRA.under _ raw)) (PRA.under _ (PRA.under _ run))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact Selected.arriveRows (beforeRow := Generate.decode r) (afterRow := Generate.decode s)
      (g := g) (z := z) (PRA.under _ (PRA.under _ raw))
      (PRA.under _ (PRA.under _ (Proof.conjRight neg))) (PRA.under _ (PRA.under _ run))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def law (k : Nat) (σ : Fin 12 → Term n) :=
  let g := σ 0
  let r := σ 1
  let s := σ 2
  let table := σ 3
  let log := σ 4
  let w := σ 5
  let ctx := σ 6
  let xs := σ 7
  let cs := σ 8
  let f := σ 9
  let L := σ 10
  let shelf := σ 11
  let z := selectedKey ctx cs f
  Formula.imp (SetNegative.negative k g r table log w ctx xs cs f)
    (.imp (landed k g r s z) (report k g s table w L shelf z f))

def proof (k : Nat) (σ : Fin 12 → Term n) : Proof [] (law k σ) :=
  .impIntro (.impIntro (arrive _ _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 12 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,SetNegative.negative,report,landed,callResult,Formula.subst,secureSub,Term.subst]
  (subst_formulas Shelf.entry Nested.archived Nested.tree Parametric.valid equalEnv
    Selected.sourceLimits Selected.branchLimits Links.pointsTo Links.compatible Travel.slot
    Shelf.stored Selected.matchAt Selected.contextAt Shelf.valid Ledger.Floyd.boardClosed Restore.relation
    WidthScan.valid Env.live Placement.part Ordinary.entry Travel.Funding.depth nonzeroTerm Internal.lower)
  all_goals simp only [History.numberSubst,Nested.world,snapshot,Env.obj,Env.nums,owner,Env.get,Exit.pos,Exit.branch,Inputs.pick,Exit.neg,TreeScan.push,Cert.details,hd,tl,tagTerm,
    selectedKey,Cert.pointer,Links.target,Links.fixedPart,Links.record,Links.site,Links.number,Links.context,
    Links.notes,Links.children,Ledger.entry,Annotation.origin,Annotation.frame,Annotation.deps,
    Annotation.left,Annotation.pivot,Annotation.page,counter,ProofTree.Context.resume,
    Travel.size,width,note,noteAt,refAt,sourceF,Shelf.source,Links.shape,Denials.rank,
    Shelf.saved,Shelf.first,Shelf.second,keyDot,markDot,amountAt,historyA,historyB,levelAt,
    savedCtx,savedXs,savedTrees,address,History.Insertion.callRow,History.returned,Travel.fields,
    Merge.output,firstTape,Merge.dot,Grid.indices,Travel.pair,Generate.decode,History.header,Sequence.Journey.addr,
    addMove,Source.cell,Action.tag,fst,snd,Formula.subst,Term.subst_one,Term.subst_zero,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 12 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end SetArrival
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