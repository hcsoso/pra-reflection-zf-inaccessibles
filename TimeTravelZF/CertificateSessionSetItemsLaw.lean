import TimeTravelZF.CertificateSessionSetItems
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

def law (k : Nat) (σ : Fin 11 → Term n) :=
  let g := σ 0
  let s := σ 1
  let table := σ 2
  let log := σ 3
  let labels := σ 4
  let tape := σ 5
  let shelf := σ 6
  let z := σ 7
  let w := σ 8
  let x := σ 9
  let q := σ 10
  Formula.conj
    (.imp (input k g s table log labels tape shelf z w (targetAt x) q)
      (output k g s table log labels tape shelf z w (targetAt x) q))
    (.imp (input k g s table log labels tape shelf z w (Collection.target x) q)
      (output k g s table log labels tape shelf z w (Collection.target x) q))

def proof (k : Nat) (σ : Fin 11 → Term n) : Proof [] (law k σ) :=
  .conjIntro (.impIntro (finish (.logical (.premise .zero)) (SetBirth.Mobile.insertClear (σ 9))))
    (.impIntro (finish (.logical (.premise .zero)) (SetBirth.Mobile.collectClear (σ 9))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 11 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,input,output,priorRows,NewHead.output,SetArrival.landed,callResult,SetSaved.holds,SetBook.tailAt,SetSaved.row,
    SetSaved.checked,Formula.subst,secureSub,Term.subst]
  (subst_formulas Selected.matchAt Selected.contextAt Shelf.valid Ledger.Floyd.boardClosed Restore.relation
    SetBirth.both Left.ReserveCheck.tree Check.tree Parametric.valid ArithmeticSeed.rows Vault.checked Tail.checks ArithmeticReturn.checks
    Deep.aligned Deep.Saved.valid Links.compatible Links.pointsTo Travel.slot Internal.lower)
  all_goals simp only [Merge.translated,Merge.count,Merge.image,Travel.plus,Env.packed,Selected.returnTree,Path.Retain.rebuild,Path.pack,Path.run,Path.runAt,Path.addr,
    Path.radius,Path.limit,Nested.Right.moved,targetAt,Collection.target,Collection.matrixAt,
    firstArg,secondArg,bodyArg,TreeScan.instr,TreeScan.fields,TreeScan.argument,
    savedCtx,savedXs,savedTrees,address,Shelf.source,Links.sourceF,
    Links.number,Links.target,Links.record,Links.site,Links.fixedPart,Links.shape,
    Denials.rank,Annotation.origin,Annotation.pivot,counter,Annotation.left,Annotation.frame,
    Annotation.page,Links.context,Annotation.deps,Links.notes,Links.children,TreeScan.push,
    selectedKey,Env.get,Exit.pos,Exit.branch,Cert.pointer,Cert.details,
    Inputs.pick,Exit.neg,note,noteAt,refAt,hd,
    tl,tagTerm,Travel.pair,Travel.size,fst,snd,
    Formula.subst,Term.subst_one,Term.subst_zero,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst,History.numberSubst,Nested.world,snapshot,Env.obj,Env.nums,
    owner,Ledger.entry,ProofTree.Context.resume,width,sourceF,Shelf.saved,
    Shelf.first,Shelf.second,keyDot,markDot,amountAt,historyA,
    historyB,levelAt,History.Insertion.callRow,History.returned,Travel.fields,Merge.output,
    firstTape,Merge.dot,Grid.indices,Generate.decode,History.header,Sequence.Journey.addr,
    addMove,Source.cell,Action.tag]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 11 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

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