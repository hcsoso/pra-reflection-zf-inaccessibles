import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLegacyProgram
import TimeTravelZF.CertificateDynamicSubst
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Left
open Support.Check (rep)

namespace Register

namespace ForSession

def nextLeft (k : Nat) (fuel : Program 1) (pol : Program 3)
    (a i log labels tape shelf args certs f origin : Term n) :=
  let g := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.packed fuel k a
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let src := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now k pol g j
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  let cs := proofs k src z x c
  pack m log labels tape (positiveEnv x) shelf (formulas z) (arguments k src z x c) cs (matrixAt z) origin

def nextRight (k : Nat) (fuel : Program 1) (pol : Program 3)
    (a i log labels tape shelf args certs f origin : Term n) :=
  let g := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.packed fuel k a
  let j := Term.unary .succ i
  let N := (header g).budget
  let src := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now k pol g j
  let w := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  let m := pairProof k N src.log (debit src.board) (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let v := Env.extended false w (lhs x)
  let pos := Depth.atom v literalCode m
  let F := bodyOf (Annotation.frame (note (selectedKey args certs f)))
  let more := pairTape k N src.log (debit src.board) tape w x c F
  pack (.unary .succ j) log (newLabels labels) more v shelf
    (Service.Least.two literalCode (Exit.neg literalCode))
    (Service.Least.two m (rhs (rhs (rhs x)))) (Service.Least.two pos (rhs (rhs (lhs c)))) literalCode origin

def compute (right : Bool) (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :=
  let next := if right then nextRight else nextLeft
  next k fuel pol a (clock t) (fst (papers t)) (snd (papers t)) (fst (localData t))
    (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def program (right : Bool) (k : Nat) (fuel : Program 1) (pol : Program 3) : Program 2 :=
  Inputs.Test.term (compute right k fuel pol (.var 0) (.var 1))


set_option pp.maxSteps 400 in
theorem computeSubst {m : Nat} (σ : Fin n → Term m) (right : Bool) (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    (compute right k fuel pol a t).subst σ =
      compute right k fuel pol (a.subst σ) (t.subst σ) := by
  cases right <;> simp only [compute,Bool.false_eq_true,ite_false,ite_true,nextLeft,nextRight,
    pack,clock,papers,localData,clauses,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reg,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.packedSub,
    arguments,positiveValue,newLabels,pairTape,rightTape,Ticket.written,Travel.snoc,
    Seal.record,Seal.Records.body,Depth.atom,TreeScan.node,Cert.header,literalCode,joinCode,
    pairProof,Seal.code,Seal.payload,Env.frozen,Series.handle,Series.body,Series.stage,Series.flag,
    roofLabel,afterBirth,enlarged,Permanent.glue,Permanent.arrows,debit,chargedBody,Target.body,
    Target.pair,companions,charge,Command.pointer,formulas,proofs,Service.Least.two,
    matrixAt,insMatrix,bodyOf,positiveTree,positiveEnv,Seal.Records.savedArg,refute,copiedTree,
    movedEnv,denyFrame,pastAt,pasteArgs,payer,physical,marker,indexAt,Seal.Match.pivot,
    Seal.Records.tick,Ledger.timeAt,Ledger.point,Travel.stamp,dots,snapshot,archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,Travel.mapped,width,parts,controls,Facts.pt,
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

def execute (right : Bool) (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    Proof Δ (.eq (.binary (program right k fuel pol) a t)
      (compute right k fuel pol a t)) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Path.binaryArgs a t)
    (compute right k fuel pol (.var 0) (.var 1))
  rw [computeSubst] at e
  exact e

end ForSession
end Register
end Left
end MobilePair
end Ticket
end SetReply
end Replay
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
