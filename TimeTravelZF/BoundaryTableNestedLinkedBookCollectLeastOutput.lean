import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRestart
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

namespace Service
namespace Least
namespace Output
open Shelf (liveTree returnedTree)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState

theorem substRebuild {m : Nat} (A : Aux.F) (σ : Fin n → Term m) (v x c : Term n) :
    (NumericLift.rebuild A v x c).subst σ =
      NumericLift.rebuild A (v.subst σ) (x.subst σ) (c.subst σ) := by
  induction A generalizing v x c <;>
    simp only [NumericLift.rebuild,TreeScan.node,Cert.header,Cert.pointer,Cert.details,
      val,Env.extended,hd,tl,lhs,rhs,snd,pair,Term.subst_zero,Term.subst_binary,
      Term.subst_unary, *]

def resume (k : Nat) (A : Aux.F) (g args certs f log shelf origin : Term n) :=
  let N := (header g).budget
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let trees := certificates A (note z) x (returnedTree k N args certs f) (savedXs z) (savedTrees shelf z)
  Synthesis.request (formulas A) trees (Ledger.Minimum.goal A) log shelf origin

def layout (k : Nat) (A : Aux.F) : Term 7 :=
  resume k A (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

def values (g args certs f log shelf origin : Term n) : Fin 7 → Term n :=
  Fin.cases g (Fin.cases args (Fin.cases certs (Fin.cases f
    (Fin.cases log (Fin.cases shelf (Fin.cases origin Fin.elim0))))))

set_option linter.unusedSimpArgs false in
theorem substRequest {m : Nat} (σ : Fin n → Term m) (args certs f log shelf origin : Term n) :
    (Synthesis.request args certs f log shelf origin).subst σ =
      Synthesis.request (args.subst σ) (certs.subst σ) (f.subst σ)
        (log.subst σ) (shelf.subst σ) (origin.subst σ) := by
  simp only [Synthesis.request,Control.callState,commandState,Path.pick,waiting,tagged,
    selectedKey,note,noteAt,Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,
    Exit.neg,TreeScan.push,Annotation.left,Annotation.frame,hd,tl,lhs,rhs,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,Term.numeral,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
theorem substCertificates {m : Nat} (σ : Fin n → Term m) (A : Aux.F) (t x c xs cs : Term n) :
    (certificates A t x c xs cs).subst σ =
      certificates A (t.subst σ) (x.subst σ) (c.subst σ) (xs.subst σ) (cs.subst σ) := by
  simp only [certificates,two,Ledger.Minimum.goal,Ledger.Minimum.offerTree,Ledger.Minimum.argument,
    Ledger.Minimum.answer,Ledger.Minimum.frame,Ledger.Minimum.question,Ledger.Minimum.Reply.base,Ledger.Minimum.Reply.indexOf,
    rebuilt,alignedTree,Regular.Refill.repack,substRebuild,ProofTree.Context.resume,val,
    joinCode,evidencePair,note,noteAt,refAt,images,Cert.pointer,Cert.details,Env.get,Shelf.saved,
    levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,Path.Retain.rebuild,Path.run,
    Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,Env.packed,Env.extended,Env.nums,
    hd,tl,lhs,rhs,record,packet,Env.obj,Exit.branch,TreeScan.node,Cert.header,Exit.neg,TreeScan.push,
    counter,Annotation.frame,tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,Term.numeral,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 400 in
theorem inst (k : Nat) (A : Aux.F) (g args certs f log shelf origin : Term n) :
    (layout k A).subst (values g args certs f log shelf origin) =
      resume k A g args certs f log shelf origin := by
  simp only [layout,resume,substRequest,substCertificates,formulas,two,Ledger.Minimum.goal,
    Shelf.returnedTree,Shelf.target,Shelf.source,Shelf.liveOwner,Nested.Right.moved,ProofTree.Context.owner,
    ProofTree.Context.resume,val,selectedKey,note,noteAt,
    savedXs,savedTrees,address,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,
    Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,size,
    hd,tl,lhs,rhs,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,charge,Command.pointer,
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
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,values,Fin.cases_zero]
  all_goals rfl

def selectors : Arguments 3 7 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let data := R queuePart
  let pairAt := R data
  let body := R (L pairAt)
  let args := L (R body)
  let book := R (R body)
  .cons (.proj 2) (.cons (L args) (.cons (R args)
    (.cons (L body) (.cons (L book) (.cons (R book) (.cons (R pairAt) .nil))))))

def program (k : Nat) (A : Aux.F) : Program 3 := .comp (Test.term (layout k A)) selectors

def read (k : Nat) (A : Aux.F) (i v g u args certs f log shelf origin : Term n) :
    let req := Service.request u args certs f log shelf origin
    let q := req
    Proof Δ (.eq (.ternary (program k A) i (pair v q) g) (resume k A g args certs f log shelf origin)) := by
  let req := Service.request u args certs f log shelf origin
  let q := req
  let σ := Generate.triple i (pair v q) g
  have e := Test.termEq (Δ := Δ) (values g args certs f log shelf origin) (layout k A)
  rw [inst] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (layout k A)) (xs := argumentTerms σ selectors)
    (.equation (.comp _ selectors σ)) ?_
  have entry := queueEq (Δ := Δ) i g (Proof.refl (pair v q))
  have data := (unaryComp .rightCode _ σ entry).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have children := (unaryComp .leftCode _ σ tail).eqTrans (pairFields.left _ _)
  have book := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  exact consEq (.equation (.proj 2 σ))
    (consEq ((unaryComp .leftCode _ σ children).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ children).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ book).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ book).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ σ info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))))

end Output
end Least
end Service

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
