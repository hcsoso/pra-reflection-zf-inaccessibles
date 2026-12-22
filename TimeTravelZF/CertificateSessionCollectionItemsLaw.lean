import TimeTravelZF.CertificateSessionCollectionItemsMove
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
namespace CollectionItems
open Arithmetic.Certificate.Parameter
open TreeScan.ClosedUse (form)
variable {v₁ : Term n}

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedPair renaming result → drawPair

def law (k : Nat) (σ : Fin 8 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let key := keyAt t
  Formula.imp (identifies .collection (sourceF (refAt (fst key))) (Annotation.frame (note key)))
    (.imp (ChallengeRead.result .collection k g v table t)
      (.imp (itemOutput k g v table t)
      (.imp (secure k g v)
      (.imp (Inputs.inRange (Generate.decode v).log .zero)
      (.imp (.eq (size (snd (papers t))) (size (Generate.decode v).log))
      (.imp (drawPair k g v s .zero)
      (.imp (positive k g s table t (σ 5) (σ 6) (σ 7))
        (carried k g s table t (σ 5) (σ 6) (σ 7)))))))))

def proof (k : Nat) : Proof [] (law k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))))
  exact finish (k := k) (g := .var 0) (v₀ := .var 1) (v₁ := .var 2) (table := .var 3)
    (t := .var 4) (z := .var 5) (y := .var 6) (h := .var 7)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

set_option linter.unusedSimpArgs false
theorem subCarry {m : Nat} (σ : Fin n → Term m) (k : Nat) (g s table t z y h : Term n) :
    (carried k g s table t z y h).subst σ = carried k (g.subst σ) (s.subst σ)
      (table.subst σ) (t.subst σ) (z.subst σ) (y.subst σ) (h.subst σ) := by
  simp only [carried,subR,Inaccessible.Induction.Provenance.Frozen.subRowSpec,rowSub]
  simp only [Generate.decode,ClosedUse.form,History.header,fst,snd,size,Term.subst_binary,Term.subst_unary,
    Term.subst,Term.subst_one,Term.subst_zero,Term.subst_ternary,Term.numeral,padLabels,Travel.snoc,
    debit,chargedBody,Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,
    Series.tapeAt,Series.batchAt,Series.stage,Series.flag,roofLabel,Target.board,Permanent.tag,
    width,Service.Least.two,nextCtx,nextVals,nextCerts,goalAt,receiverFrame,ProofTree.Context.resume,
    Exit.branch,Annotation.frame,Annotation.counter,Env.extended,Env.obj,Env.nums,Env.packed,
    TreeScan.push,Travel.pair,lhs,rhs,hd,tl,tagTerm,addMove,Action.tag,Permanent.roof,Source.cell,firstTape,
    keyAt,papers,GraphReply.context,GraphReply.goal,question,valueAt,selectedKey,note,noteAt,
    Shelf.source,sourceF,Links.context,savedCtx,savedXs,savedTrees,address,Links.number,refAt,liveTree,returnedTree,
    Shelf.target,ProofTree.Context.resume,Exit.branch,ProofTree.Move.proofAt,Shelf.liveOwner,ProofTree.Context.owner,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,
    Annotation.frame,counter,Annotation.deps,Annotation.origin,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,Grid.indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,
    Nested.Right.run,Nested.Right.moved,Env.packed,Env.obj,Env.nums,translated,Merge.count,size,
    hd,Travel.pair,fst,snd,clauses,localData,Term.subst_one,Term.numeral,Term.subst_zero,Term.subst_binary,
    Term.subst_unary]

  all_goals rfl

theorem subPair {m : Nat} (σ : Fin n → Term m) (k : Nat) (g v s x : Term n) :
    (drawPair k g v s x).subst σ =
      drawPair k (g.subst σ) (v.subst σ) (s.subst σ) (x.subst σ) := by
  simp only [drawPair,Formula.subst,History.seriesSubst]
  (subst_formulas SourceBudget.spent)
  all_goals simp only [Generate.decode,History.header,fst,snd,size,Term.subst_binary,Term.subst_unary,
    Term.subst,Term.subst_one,Term.subst_zero,Term.subst_ternary,Term.numeral,padLabels,Travel.snoc,
    debit,chargedBody,Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,
    Series.tapeAt,Series.batchAt,Series.stage,Series.flag,roofLabel,Target.board,Permanent.tag,
    width,Service.Least.two,nextCtx,nextVals,nextCerts,goalAt,receiverFrame,ProofTree.Context.resume,
    Exit.branch,Annotation.frame,Annotation.counter,Env.extended,Env.obj,Env.nums,Env.packed,
    TreeScan.push,Travel.pair,lhs,rhs,hd,tl,tagTerm,addMove,Action.tag,Permanent.roof,Source.cell,firstTape,
    keyAt,papers,GraphReply.context,GraphReply.goal,question,valueAt,selectedKey,note,noteAt,
    Shelf.source,sourceF,Links.context,savedCtx,savedXs,savedTrees,address,Links.number,refAt,liveTree,returnedTree,
    Shelf.target,ProofTree.Context.resume,Exit.branch,ProofTree.Move.proofAt,Shelf.liveOwner,ProofTree.Context.owner,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,
    Annotation.frame,counter,Annotation.deps,Annotation.origin,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,Grid.indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,
    Nested.Right.run,Nested.Right.moved,Env.packed,Env.obj,Env.nums,translated,Merge.count,size,
    hd,Travel.pair,fst,snd,clauses,localData,Term.subst_one,Term.numeral,Term.subst_zero,Term.subst_binary,
    Term.subst_unary]

  all_goals rfl

theorem subPositive {m : Nat} (σ : Fin n → Term m) (k : Nat) (g s table t z y h : Term n) :
    (positive k g s table t z y h).subst σ = positive k (g.subst σ) (s.subst σ)
      (table.subst σ) (t.subst σ) (z.subst σ) (y.subst σ) (h.subst σ) := by
  (subst_formulas positive)
  all_goals simp only [Generate.decode,History.header,Term.subst_unary,fst,snd]
  all_goals rfl

theorem lawSub (k : Nat) (σ : Fin 8 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,secureSub,outputSub,subCarry,subPair,subPositive,Term.subst,Term.subst_zero]
  (subst_formulas identifies sourceF refAt Annotation.frame note keyAt ChallengeRead.result Inputs.inRange)
  all_goals simp only [Generate.decode,History.header,Term.subst_unary,fst,snd,size,papers,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 8 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end CollectionItems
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
