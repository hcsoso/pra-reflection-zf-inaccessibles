import TimeTravelZF.CertificateSessionMinimumContextLeastArrive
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

namespace StaticLeast
open Service.Least
open Ledger Path.Retain Reindex
open Service.Least.Drawing (basis stack stashAt appendRecords)
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

open Service.Least.Drawing
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open Library.Encode (presentAt)
open Links (memberBridge)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
variable {op : Numeric.LeastLeaf.Op} {o m : Nat}


def rule (op : LeastLeaf.Op) (Γ : Aux.Ctx) (k : Nat) (σ : Fin 5 → Term n) :=
  let u := σ 0
  let g := σ 1
  let v := σ 2
  let s := σ 3
  let table := σ 4
  let src := Generate.decode v
  let t := snd (snd u)
  let log := fst (Replay.books t)
  let shelf := snd (Replay.books t)
  let labels := fst t
  let tape := fst (snd u)
  let w := fst (Replay.data t)
  let ctx := Read.context u
  let xs := snd (Replay.inputs t)
  let cs := fst (Replay.evidence t)
  Formula.imp (op.test Γ (Read.subject u) ctx)
    (.imp (secure k g v) (.imp (Inputs.inRange src.log .zero)
    (.imp (.eq (Command.pointer src.board) .zero)
    (.imp (Env.live (width k src.board) (Env.obj w))
    (.imp (Internal.lower (header g).budget (required (Minimum.goal op.predicate)))
    (.imp (matchesRow (Generate.decode s)
      (Batch.Roofs.write k (header g) src (.unary .succ (Truth.value w op.term))))
    (.imp (group k g v table labels tape log shelf w ctx xs cs)
      (output op k g v s table labels tape log shelf w ctx xs cs))))))))

def proof (ok : op.tree.check o m Γ = true) (k : Nat) : Proof [] (rule op Γ k Term.var) := by
  repeat apply Proof.impIntro
  let u := Term.var (n := 5) 0
  let t := snd (snd u)
  exact arrive (g := .var 1) (k := k) (v := .var 2) (s := .var 3) (table := .var 4)
    (x := Read.subject u) (w := fst (Replay.data t)) (labels := fst t) (tape := fst (snd u))
    (log := fst (Replay.books t)) (shelf := snd (Replay.books t)) (ctx := Read.context u)
    (xs := snd (Replay.inputs t)) (cs := fst (Replay.evidence t)) ok
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

open Arithmetic.PRA.Specialize Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3600000

theorem groupSub {m : Nat} (σ : Fin n → Term m) (k : Nat) (g v table labels tape log shelf w ctx xs cs : Term n) :
    (group k g v table labels tape log shelf w ctx xs cs).subst σ =
      group k (g.subst σ) (v.subst σ) (table.subst σ) (labels.subst σ) (tape.subst σ)
        (log.subst σ) (shelf.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ) := by
  (subst_formulas group)
  all_goals simp only [Generate.decode,header,fst,snd,Term.subst_unary]
  all_goals rfl

theorem ruleSub (σ : Fin 5 → Term n) :
    (rule op Γ k Term.var).subst σ = rule op Γ k σ := by
  simp only [rule,Formula.subst,secureSub,Term.subst,output,groupSub]
  (subst_formulas LeastLeaf.Op.test Read.subject Read.context Inputs.inRange Command.pointer
    Env.live Internal.lower matchesRow)
  all_goals simp only [Batch.Roofs.write,Series.Dynamic.pagesAt,Series.Dynamic.boardAt,Series.Dynamic.output,
    Permanent.run,Target.runBatch,Series.Dynamic.batchCode,tl,Generate.decode,debit,Command.charge,
    Command.pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,History.header,
    addMove,Source.cell,Action.tag,Replay.books,Replay.data,Replay.evidence,
    Service.Least.Output.substRebuild,Env.obj,width,required,Service.Least.two,Truth.value,targetFormula,Service.Least.formulas,Service.Least.Drawing.dataAt,Service.Least.Drawing.seed,
    Initial.Journal.pack,Initial.Iterate.pack,Initial.rootTrees,Service.Least.Drawing.pick,
    Initial.Journal.substRun,Initial.Journal.bookAt,Initial.Journal.tokens,Initial.Journal.proofsAt,
    Initial.Iterate.values,Initial.Iterate.trees,Initial.treesAt,Initial.arguments,Minimum.goal,Minimum.offerTree,
    Minimum.argument,Minimum.frame,Minimum.question,Minimum.liftedGoal,rebuilt,Service.Regular.Refill.repack,
    val,joinCode,evidencePair,note,noteAt,refAt,images,Cert.pointer,Cert.details,
    Env.get,Shelf.saved,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,Nested.record,packet,
    Join.aligned,Inputs.pick,Exit.pos,ProofTree.Context.owner,Path.Retain.rebuild,Path.run,Path.runAt,
    Path.pack,Path.addr,Path.radius,Path.limit,plus,Env.extended,hd,paddedAt,Labels.blanks,
    TreeScan.node,Cert.header,Exit.neg,TreeScan.push,tagTerm,Travel.pair,fst,snd,
    Term.subst_one,Term.subst_zero,Term.numeral,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Slot 2}
    (ok : op.tree.check o m Γ = true)
    (cap : Slot.formulaPeak (rule op Γ k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (rule op Γ k σ) := by
  rw [← ruleSub]
  exact .fixed σ (proof ok k) cap
end StaticLeast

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
