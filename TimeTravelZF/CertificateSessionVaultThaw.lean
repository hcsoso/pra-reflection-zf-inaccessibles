import TimeTravelZF.CertificateSessionReturnItems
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


namespace SetItems
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairStep renaming result → pairData
set_option maxHeartbeats 3000000

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.LinkCall renaming resultAt → callResult
variable {v₁ v₂ v₃ v₄ : Term n}
set_option maxHeartbeats 8000000

open Path.Retain
def scanAt (k : Nat) (s labels tape L shelf : Term n) :=
  Vault.Scan.holds k labels tape (Generate.decode s).log L shelf

def thaw (neg : Proof Δ (SetNegative.negative k g r table log w ctx xs cs f))
    (run : Proof Δ (SetArrival.landed k g r s (selectedKey ctx cs f)))
    (store : Proof Δ (SetStore.kept k g s table L shelf))
    (book : Proof Δ (SetBook.after k s L shelf labels))
    (cells : Proof Δ (scanAt k s labels tape L shelf))
    (hit : Proof Δ (Links.pointsTo L (size L) (Shelf.source (selectedKey ctx cs f))
      (note (selectedKey ctx cs f)) (refAt (fst (selectedKey ctx cs f))))) :
    Proof Δ (priorRows k s labels tape shelf (selectedKey ctx cs f)) := by
  let z := selectedKey ctx cs f
  have slot := Proof.conjLeft (Proof.conjRight hit)
  exact Vault.thawAtRows (g := g) (beforeRow := Generate.decode r) (afterRow := Generate.decode s)
    (z := z) (Nested.denial (Proof.conjLeft neg)) run hit (Store.lookup store slot)
    (Proof.conjLeft book) (.conjRight (.conjRight (.conjLeft run)))
    (Book.lookup (Proof.conjRight book) slot) (Vault.Scan.lookup cells slot)


def vaultLaw (k : Nat) (σ : Fin 14 → Term n) :=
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
  let labels := σ 12
  let tape := σ 13
  Formula.imp (SetNegative.negative k g r table log w ctx xs cs f)
    (.imp (SetArrival.landed k g r s (selectedKey ctx cs f))
    (.imp (SetStore.kept k g s table L shelf)
    (.imp (SetBook.after k s L shelf labels)
    (.imp (scanAt k s labels tape L shelf)
    (.imp (Links.pointsTo L (size L) (Shelf.source (selectedKey ctx cs f)) (note (selectedKey ctx cs f)) (refAt (fst (selectedKey ctx cs f))))
    (priorRows k s labels tape shelf (selectedKey ctx cs f)))))))

def vaultProof (k : Nat) (σ : Fin 14 → Term n) : Proof [] (vaultLaw k σ) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (thaw (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.zero))))))) (Proof.logical (.premise (.succ (.succ (.succ (.zero)))))) (Proof.logical (.premise (.succ (.succ (.zero))))) (Proof.logical (.premise (.succ (.zero)))) (Proof.logical (.premise (.zero)))))))))

set_option linter.unusedSimpArgs false in
theorem vaultSub (σ : Fin 14 → Term n) : (vaultLaw k Term.var).subst σ = vaultLaw k σ := by
  simp only [vaultLaw,SetNegative.negative,SetStore.kept,SetBook.after,priorRows,scanAt,SetArrival.landed,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.LinkCall.resultAt,Formula.subst,secureSub,Term.subst]
  (subst_formulas Shelf.entry Nested.archived Nested.tree Parametric.valid equalEnv
    Book.holds Vault.Scan.holds Vault.checked Store.holds Tail.checks Links.pointsTo Links.compatible Travel.slot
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

def vaultAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (vaultLaw k Term.var) < S.arity)
    (σ : Fin 14 → Term n) : Procedure S Δ (vaultLaw k σ) := by
  rw [← vaultSub]
  exact .fixed σ (vaultProof _ _) bound

end SetItems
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