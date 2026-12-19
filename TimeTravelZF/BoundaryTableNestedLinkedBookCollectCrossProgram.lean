import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossAdvance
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
namespace Answer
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
namespace Queue
open Left.Register (clock papers localData clauses)

def computeFive (k : Nat) (init : Program 1) (rest fallback : Program 3) (a t : Term n) :=
  nextFive k init rest fallback a (Left.Register.clock t) (fst (papers t)) (snd (papers t)) (fst (localData t))
    (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def stepFive (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 2 :=
  Inputs.Test.term (computeFive k init rest fallback (.var 0) (.var 1))

set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 350 in
theorem substFive {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a t : Term n) :
    (computeFive k init rest fallback a t).subst σ =
      computeFive k init rest fallback (a.subst σ) (t.subst σ) := by
  simp only [computeFive,nextFive,Left.Register.pack,Left.Register.clock,Left.Register.papers,Left.Register.localData,Left.Register.clauses,Travel.snoc,Batch.Mixed.now,Batch.Mixed.reg,inputSubst,arguments,positiveValue,Ordinary.bump,formulas,proofs,Service.Least.two,
    yesTree,noTree,roofImage,receiverAt,recipient,conclusion,movedMatrix,negative,refutation,copyAt,
    member,Seal.Back.combinedTree,Seal.Back.roofFormula,Depth.atom,Depth.pairProof,TreeScan.node,Cert.header,
    evidencePair,matrixCert,denialCert,matrixValue,oldEnv,newEnv,witnessAt,matrix,Answer.target,denialEnv,
    argsOf,bodyOf,Support.Check.Origin.colMatrix,rep,prior,tick,Exit.key,travelData,keyRecord,Return.marker,
    debit,parts,companions,charge,Command.pointer,controls,chargedBody,Target.body,Target.pair,
    width,Merge.image,Permanent.record,targetJoin,joinCode,
    Shelf.returnedTree,Shelf.target,Shelf.source,Shelf.liveOwner,Nested.Right.moved,ProofTree.Context.owner,
    ProofTree.Context.resume,selectedKey,note,noteAt,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,Grid.indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,Travel.plus,
    Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,Travel.size,
    hd,tl,lhs,rhs,header,Generate.decode,Env.obj,Exit.branch,Exit.neg,TreeScan.push,sourceF,
    Links.fixedPart,Links.site,Annotation.origin,Annotation.counter,Annotation.frame,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,History.numberSubst,Term.numeral,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary]
  all_goals rfl

def runFive (old : Proof Δ (live k init rest fallback scanner a table t))
    (which : Proof Δ (Left.Register.modeAt 5 t)) :
    Proof Δ (advanced k init rest fallback scanner a (Left.Register.clock t) table
      (.binary (stepFive k init rest fallback) a t)) := by
  have h := advance old (Proof.conjLeft which) (Proof.conjRight which)
  have e := Inputs.Test.termEq (Δ := Δ) (Path.binaryArgs a t)
    (computeFive k init rest fallback (.var 0) (.var 1))
  rw [substFive] at e
  exact .conjIntro ((mapOne .leftCode (mapOne .leftCode e)).eqTrans (.conjLeft h))
    (Left.Dual.move e.symmEq (.conjRight h))

def fiveLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t : Term n) :=
  Formula.imp (live k init rest fallback scanner a table t)
    (.imp (Left.Register.modeAt 5 t)
      (advanced k init rest fallback scanner a (Left.Register.clock t) table
        (.binary (stepFive k init rest fallback) a t)))

def fiveInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (fiveLaw k init rest fallback scanner (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (runFive (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Queue
end Answer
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
