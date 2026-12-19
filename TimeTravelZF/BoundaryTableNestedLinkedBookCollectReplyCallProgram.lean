import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyCallStep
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

def selected (t : Term n) :=
  selectedKey (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))

def modeAt (d : Nat) (t : Term n) :=
  Formula.conj (.eq (Annotation.left (note (selected t))) .zero)
    (.eq (Service.mode (note (selected t))) (.numeral d))

def compute (right : Bool) (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) (a t : Term n) :=
  let next := if right then nextRight else nextLeft
  next k init other rest alternate fallback a (clock t) (fst (papers t)) (snd (papers t)) (fst (localData t))
    (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def program (right : Bool) (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) : Program 2 :=
  Inputs.Test.term (compute right k init other rest alternate fallback (.var 0) (.var 1))

set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 400 in
theorem computeSubst {m : Nat} (σ : Fin n → Term m) (right : Bool) (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) (a t : Term n) :
    (compute right k init other rest alternate fallback a t).subst σ =
      compute right k init other rest alternate fallback (a.subst σ) (t.subst σ) := by
  cases right <;> simp only [compute,Bool.false_eq_true,ite_false,ite_true,nextLeft,nextRight,
    pack,clock,papers,localData,clauses,Batch.Mixed.now,Batch.Mixed.reg,inputSubst,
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
    ProofTree.Context.resume,selectedKey,note,noteAt,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,Grid.indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,Travel.plus,
    Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,Travel.size,
    hd,tl,lhs,rhs,header,Generate.decode,Env.obj,Exit.branch,Exit.neg,TreeScan.push,sourceF,
    Links.fixedPart,Links.site,Annotation.origin,Annotation.counter,Annotation.frame,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,History.numberSubst,Term.numeral,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,History.numberSubst]
  all_goals rfl

def execute (right : Bool) (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) (a t : Term n) :
    Proof Δ (.eq (.binary (program right k init other rest alternate fallback) a t)
      (compute right k init other rest alternate fallback a t)) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Path.binaryArgs a t)
    (compute right k init other rest alternate fallback (.var 0) (.var 1))
  rw [computeSubst] at e
  exact e

def move (e : Proof Δ (.eq t u))
    (old : Proof Δ (state k init other rest alternate fallback scanner a table t)) :
    Proof Δ (state k init other rest alternate fallback scanner a table u) := by
  let A : Formula 3 := state k init other rest alternate fallback scanner (.var 1) (.var 2) (.var 0)
  let env := fun x : Term n => Generate.triple x a table
  have H (x : Term n) : A.subst (env x) = state k init other rest alternate fallback scanner a table x := by
    unfold A
    rw [stateSubst]
    rfl
  rw [← H] at old ⊢
  exact Annotation.transport (A := A) (stateFree k init other rest alternate fallback scanner _ _ _)
    (Annotation.consEq e (fun _ => .refl _)) old

def run (right : Bool)
    (old : Proof Δ (state k init (routeAt k other) rest (Queue.route k alternate) fallback scanner a table t))
    (which : Proof Δ (modeAt (if right then 4 else 3) t)) :
    Proof Δ (advanced k init other rest alternate fallback scanner a (clock t) table
      (.binary (program right k init other rest alternate fallback) a t)) := by
  have h : Proof Δ (advanced k init other rest alternate fallback scanner a (clock t) table
      (compute right k init other rest alternate fallback a t)) := by
    cases right
    · exact advanceLeft old (.conjLeft which) (.conjRight which)
    · exact advanceRight old (.conjLeft which) (.conjRight which)
  have e := execute (Δ := Δ) right k init other rest alternate fallback a t
  exact .conjIntro ((mapOne .leftCode (mapOne .leftCode e)).eqTrans (.conjLeft h))
    (move e.symmEq (.conjRight h))

def runLaw (right : Bool) (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) (scanner : Program 3)
    (a table t : Term n) :=
  Formula.imp (state k init (routeAt k other) rest (Queue.route k alternate) fallback scanner a table t)
    (.imp (modeAt (if right then 4 else 3) t)
      (advanced k init other rest alternate fallback scanner a (clock t) table
        (.binary (program right k init other rest alternate fallback) a t)))

def runInPRA (right : Bool) (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) (scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (runLaw right k init other rest alternate fallback scanner (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (run right (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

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
