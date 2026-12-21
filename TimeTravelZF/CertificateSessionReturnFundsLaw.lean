import TimeTravelZF.CertificateSessionReturnFunds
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


namespace ReturnFunds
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

def law (k : Nat) (σ : Fin 14 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let t := σ 3
  let r := σ 4
  let q := σ 5
  let o := σ 6
  let table := σ 7
  let log := σ 8
  let labels := σ 9
  let tape := σ 10
  let pc := σ 11
  let w := σ 12
  let x := σ 13
  Formula.imp (SetPages.stages k g v s t r q o)
    (.imp (pairData k g s t)
    (.imp (secure k g v)
    (.imp (Inputs.inRange (Generate.decode v).log .zero)
    (.imp (secure k g s)
    (.imp (Inputs.inRange (Generate.decode s).log .zero)
    (.imp (secure k g t)
    (.imp (Inputs.inRange (Generate.decode t).log .zero)
    (.imp (fundedPages k labels tape (header g).budget (Generate.decode v).log table log)
    (.imp (Credit.funded log)
    (.imp (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x))
    (result k g v s t q table log labels tape pc w x)))))))))))

def proof (k : Nat) (σ : Fin 14 → Term n) : Proof [] (law k σ) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (both (σ 11) (σ 12) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (Proof.logical (.premise (.succ (.succ (.succ (.succ (.zero))))))) (Proof.logical (.premise (.succ (.succ (.succ (.zero)))))) (Proof.logical (.premise (.succ (.succ (.zero))))) (Proof.logical (.premise (.succ (.zero)))) (Proof.logical (.premise (.zero))))))))))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 14 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,result,SetPages.stages,SetStore.kept,secureSub,Formula.subst,Term.subst]
  (subst_formulas matchesRow pairData SourceBudget.spent Inputs.inRange fundedPages Credit.funded Ordinary.entry Travel.Funding.depth SetBirth.funds Refill.reserve Left.ReserveCheck.Tape.valid Check.Cells.valid)
  all_goals simp only [InsertRows.finalLog,Collection.serviceLog,Collection.serviceFrame,Permanent.level,Inaccessible.Induction.Provenance.Restart.Cutoff.rootSub,CollectRequest.anchorAt,Ordinary.bump,Support.Check.Origin.colMatrix,Support.Check.Origin.insMatrix,Command.askTrip,Command.ticket,TreeScan.targetJoin,padLabels,ReturnCode.packed,ReturnCode.carry,Dispatch.tagged,Block.sendLink,labelsAfter,padSub,
    Nested.Right.moved,Support.Check.Origin.label,pt,History.Insertion.roofs,History.pairRow,History.seriesSubst,
    Series.tapeAt,Series.batchAt,Target.board,Permanent.tag,firstTape,Travel.fields,
    Merge.cap,Merge.output,Merge.image,remaining,Merge.translated,Merge.count,
    Travel.size,Frame.fuel,History.Insertion.issue,History.Insertion.row,History.Insertion.log,History.Insertion.board,
    History.Insertion.firstLog,History.Insertion.secondLog,History.Insertion.firstRoof,History.Insertion.base,History.Insertion.batch,Permanent.roof,
    Permanent.insert,Permanent.level,Target.savedPage,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,insertLabel,roofLabel,Term.subst_one,History.header,Generate.decode,
    debit,Command.charge,Command.pointer,parts,companions,controls,
    chargedBody,Target.body,Target.pair,addMove,Source.cell,Action.tag,
    Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_zero,Term.subst,Fin.cases_zero,numberSubst,Selected.keyAt,Collection.ticket,
    targetAt,Collection.target,Collection.matrixAt,firstArg,secondArg,bodyArg,
    TreeScan.argument,TreeScan.instr,TreeScan.fields,TreeScan.push,selectedKey,Cert.pointer,
    Cert.details,Inputs.pick,Exit.neg,Exit.pos,Exit.branch,Env.get,
    Env.obj,width,Annotation.left,Annotation.origin,note,noteAt,
    refAt,trip,ChoiceBatch.pasteData,levelAt,Shelf.first,Shelf.second,
    Shelf.saved,amountAt,historyA,historyB,markDot,Grid.indices,
    keyDot,required,leftHole,rightHole,Support.Check.Origin.colHole,Support.Check.Origin.charge,
    hd,tl,tagTerm,joinCode,Formula.subst,History.numberSubst,
    Nested.world,snapshot,Env.nums,owner,Links.target,Links.fixedPart,
    Links.record,Links.site,Links.number,Links.context,Links.notes,Links.children,
    Ledger.entry,Annotation.frame,Annotation.deps,Annotation.pivot,Annotation.page,counter,
    ProofTree.Context.resume,sourceF,Shelf.source,Links.shape,Denials.rank,savedCtx,
    savedXs,savedTrees,address,History.Insertion.callRow,History.returned,Merge.dot,
    Sequence.Journey.addr,Travel.mapped,Annotation.counter,Birth.roof,Prefix.Check.body,Prefix.Check.entries,
    Path.pack,Path.run,Path.runAt,Path.addr,Path.radius,Path.limit,
    Travel.snoc,nextLog,specialNote,specialRef,triggerFrame,Env.saved,
    header,Env.packed,Links.ref,Annotation.encode,OrdinaryCall.append,Series.handle,
    Series.body,Series.logAt,time,Inputs.Archive.Ledger.entry,Series.stage,plus,
    Series.flag,savedPage]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 14 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end ReturnFunds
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