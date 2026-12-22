
import TimeTravelZF.CertificateSessionPairLeftResult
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


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → leftGeometryAt
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → leftTrip
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairLeft (completeSub)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairLeft renaming resultAt → leftResult
open Replay.SetReply.Ticket.MobilePair.Left
open Support.Check.Origin (insMatrix)

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (subR)
def leftRowsLaw (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let src := Generate.decode v
  let N := (header g).budget
  Formula.imp (result false k g v t)
    (.imp (itemOutput k g v table t)
    (.imp (fundedPages k (snd (papers t)) (fst (localData t)) N src.log table (fst (papers t)))
    (.imp (secure k g v)
    (.imp (Inputs.inRange src.log .zero)
    (.imp (leftGeometryAt k v)
    (.imp (leftResult k v s (keyAt t) (valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t)))
      (fst (snd (snd (clauses t))))))
      (leftRows k g v s table t)))))))

def leftRowsProof (k : Nat) : Proof [] (leftRowsLaw k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (?_)))))))
  exact finishLeft (k := k) (g := .var 0) (v := .var 1) (s := .var 2) (table := .var 3) (t := .var 4)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.conjLeft (.conjRight (.logical (.premise (.succ .zero)))))
    (.logical (.premise .zero))

set_option linter.unusedSimpArgs false in
theorem leftRowsSub (k : Nat) (σ : Fin 5 → Term n) :
    (leftRowsLaw k Term.var).subst σ = leftRowsLaw k σ := by
  simp only [leftRowsLaw,Formula.subst,secureSub,outputSub,
    Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry.subHolds,
    Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairLeft.resultSub,
    leftRows,subR,subItems,Term.subst]
  (subst_formulas result fundedPages Inputs.inRange)
  all_goals simp only [valueAt,keyAt,clauses,localData,↓reduceIte,Bool.false_eq_true,Term.subst,
    Left.arguments,positiveValue,newLabels,pairTape,rightTape,Ticket.written,Travel.snoc,
    Seal.record,Seal.Records.body,Depth.atom,TreeScan.node,Cert.header,literalCode,joinCode,
    Ticket.pairProof,Seal.code,Seal.payload,Env.frozen,Series.handle,Series.body,Series.stage,Series.flag,
    roofLabel,afterBirth,enlarged,Permanent.glue,Permanent.arrows,debit,chargedBody,Target.body,
    Target.pair,companions,charge,Command.pointer,Left.formulas,Left.proofs,Service.Least.two,
    Left.matrixAt,insMatrix,bodyOf,positiveTree,positiveEnv,Seal.Records.savedArg,refute,copiedTree,
    movedEnv,denyFrame,pastAt,pasteArgs,payer,Left.physical,Left.marker,Left.indexAt,Seal.Match.pivot,
    Seal.Records.tick,Ledger.timeAt,Ledger.point,Travel.stamp,dots,snapshot,Supply.archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,Travel.mapped,Permanent.width,parts,controls,Facts.pt,
    Shelf.returnedTree,Shelf.target,Shelf.source,Shelf.liveOwner,Nested.Right.moved,ProofTree.Context.owner,
    ProofTree.Context.resume,selectedKey,note,noteAt,refAt,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,Grid.indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,Travel.plus,
    Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,Travel.size,
    hd,tl,lhs,rhs,header,Generate.decode,Env.obj,Exit.branch,Exit.neg,TreeScan.push,sourceF,
    Annotation.origin,Annotation.counter,Annotation.frame,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,History.numberSubst,Term.numeral,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,History.numberSubst]
  all_goals rfl

def leftRowsAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Slot.formulaPeak (leftRowsLaw k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (leftRowsLaw k σ) := by
  rw [← leftRowsSub]
  exact .fixed σ (leftRowsProof k) bound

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
