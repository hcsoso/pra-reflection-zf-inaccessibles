import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularRestart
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
namespace Regular
namespace Refill
namespace Output
open Seal.Regular.Gate (firstRep)
open Seal.Regular (question depsCtx stash goal)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState

def resume (k : Nat) (g reg args certs f log shelf origin : Term n) :=
  let src := Generate.decode reg
  let z := selectedKey args certs f
  let X := firstRep (Annotation.frame (note z))
  let y := Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let m := payload k g args certs f
  let nextLog := Cutting.extended k (header g).budget .zero question .zero log
    (Seal.Regular.frame X y) (stash d m) depsCtx src
  let w := Seal.Regular.frame X y
  let N := (header g).budget
  let c := Env.get (savedTrees shelf z) .zero
  let tree := Cutting.cert k N .zero question .zero log w (stash d m) depsCtx src
  let x := Cutting.value k N .zero .zero w (stash d m) src
  let stack := Travel.snoc shelf (pairTrees X y d c m)
  Synthesis.request (TreeScan.push goal depsCtx)
    (TreeScan.push (witness w y m x tree) (pairTrees X y d c m)) goal nextLog stack origin

def layout (k : Nat) : Term 8 :=
  resume k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def values (g reg args certs f log shelf origin : Term n) : Fin 8 → Term n :=
  Fin.cases g (Fin.cases reg (Fin.cases args (Fin.cases certs (Fin.cases f
    (Fin.cases log (Fin.cases shelf (Fin.cases origin Fin.elim0)))))))

set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 400 in
theorem inst (k : Nat) (g reg args certs f log shelf origin : Term n) :
    (layout k).subst (values g reg args certs f log shelf origin) =
      resume k g reg args certs f log shelf origin := by
  simp only [layout,resume,Synthesis.request,Control.callState,commandState,Path.pick,waiting,tagged,
    witness,argument,swappedTree,repack,pairTrees,negative,Seal.Regular.memberTree,
    Seal.Regular.goal,Seal.Regular.target,Seal.Regular.overlap,Seal.Regular.question,Seal.Regular.depsCtx,
    Seal.Regular.frame,Seal.Regular.stash,Seal.Regular.Gate.firstRep,val,
    Cutting.extended,Cutting.memo,Cutting.value,Cutting.cert,Cutting.ptr,
    Depth.atom,joinCode,evidencePair,Regular.candidate,payload,selectedKey,note,noteAt,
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

def selectors : Arguments 3 8 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let data := R queuePart
  let req := R data
  let pairAt := R (R req)
  let body := R (L pairAt)
  let args := L (R body)
  let book := R (R body)
  .cons (.proj 2) (.cons (L data) (.cons (L args) (.cons (R args)
    (.cons (L body) (.cons (L book) (.cons (R book) (.cons (R pairAt) .nil)))))))

def program (k : Nat) : Program 3 := .comp (Test.term (layout k)) selectors

def read (k : Nat) (i v g reg u args certs f log shelf origin : Term n) :
    let req := Service.request u args certs f log shelf origin
    let q := tagged 15 (pair reg req)
    Proof Δ (.eq (.ternary (program k) i (pair v q) g) (resume k g reg args certs f log shelf origin)) := by
  let req := Service.request u args certs f log shelf origin
  let q := tagged 15 (pair reg req)
  let σ := Generate.triple i (pair v q) g
  have e := Test.termEq (Δ := Δ) (values g reg args certs f log shelf origin) (layout k)
  rw [inst] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (layout k)) (xs := argumentTerms σ selectors)
    (.equation (.comp _ selectors σ)) ?_
  have entry := queueEq (Δ := Δ) i g (Proof.refl (pair v q))
  have data := (unaryComp .rightCode _ σ entry).eqTrans (pairFields.right _ _)
  have saved := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have code := (unaryComp .rightCode _ σ saved).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have children := (unaryComp .leftCode _ σ tail).eqTrans (pairFields.left _ _)
  have book := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  exact consEq (.equation (.proj 2 σ))
    (consEq ((unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ children).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ children).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ book).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ book).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ σ info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))))))

end Output
end Refill
end Regular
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
