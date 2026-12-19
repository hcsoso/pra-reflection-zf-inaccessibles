import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularReload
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain
open Left.Register (clock papers localData clauses)
def compute (k : Nat) (pol : Program 3) (a t : Term n) :=
  nextRegister k pol a (clock t) (fst (papers t)) (snd (papers t)) (fst (localData t))
    (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def machine (k : Nat) (pol : Program 3) : Program 2 :=
  Inputs.Test.term (compute k pol (.var 0) (.var 1))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4800000 in
set_option pp.maxSteps 400 in
theorem computeSubst (k : Nat) (pol : Program 3) (a t : Term n) :
    (compute k pol (.var 0) (.var 1)).subst (Path.binaryArgs a t) = compute k pol a t := by
  have oneArg : (Fin.cases (motive := fun _ : Fin 2 => Term n) a (fun i => Fin.cases t Fin.elim0 i) 1) = t := rfl
  simp only [oneArg,compute,nextRegister,Left.Register.pack,clock,papers,localData,clauses,Batch.Mixed.now,
    Batch.Mixed.reg,inputSubst,padLabels,Service.Regular.Refill.witness,Service.Regular.Refill.argument,swappedTree,repack,pairTrees,Service.Regular.Refill.negative,Seal.Regular.memberTree,
    Seal.Regular.goal,Seal.Regular.target,Seal.Regular.overlap,Seal.Regular.question,Seal.Regular.depsCtx,
    Seal.Regular.frame,Seal.Regular.stash,Seal.Regular.Gate.firstRep,val,
    Cutting.extended,Cutting.memo,Cutting.value,Cutting.cert,Cutting.ptr,
    Depth.atom,joinCode,evidencePair,Service.Regular.candidate,Service.Regular.Refill.payload,selectedKey,note,noteAt,
    savedXs,savedTrees,address,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,
    Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,size,
    hd,tl,lhs,rhs,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,Command.charge,Command.pointer,
    controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,record,
    packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,
    TreeScan.node,Cert.header,Exit.neg,TreeScan.push,OrdinaryCall.append,Links.target,
    Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,History.numberSubst,Term.subst,Path.binaryArgs,Fin.cases_zero]
  all_goals rfl

def execute (k : Nat) (pol : Program 3) (a t : Term n) :
    Proof Δ (.eq (.binary (machine k pol) a t) (compute k pol a t)) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Path.binaryArgs a t) (compute k pol (.var 0) (.var 1))
  rw [computeSubst] at e
  exact e

def advance (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a table t : Term n) :=
  let pol := Left.policyAt k init other rest alternate fallback
  let u := Term.binary (machine k pol) a t
  Formula.conj (.eq (clock u) (.unary .succ (.unary .succ (.unary .succ (clock t)))))
    (Vault.state k init other rest alternate fallback scanner a table u)

def run (old : Proof Δ (Vault.state k init other rest alternate fallback scanner a table t))
    (h : Proof Δ (Left.Register.modeAt 1 t)) :
    Proof Δ (advance k init other rest alternate fallback scanner a table t) := by
  let pol := Left.policyAt k init other rest alternate fallback
  have e := execute (Δ := Δ) k pol a t
  have next := resume (.conjLeft old) (.conjRight old) (.conjLeft h) (.conjRight h)
  have eq := Annotation.head (Annotation.head e)
  exact .conjIntro eq (.conjIntro (Left.Dual.move e.symmEq (.conjLeft next))
    (Vault.move e.symmEq (.conjRight next)))

def runLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) (a table t : Term n) :=
  Formula.imp (Vault.state k init other rest alternate fallback scanner a table t)
    (.imp (Left.Register.modeAt 1 t) (advance k init other rest alternate fallback scanner a table t))

def runInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (runLaw k init other rest alternate fallback scanner (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (run (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
end Refill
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
