import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularPoint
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
namespace Initial
namespace Resume
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState

def resume (k : Nat) (g reg w ctx xs cs log shelf j l origin : Term n) :=
  let X := Facts.pt w l
  let y := Facts.pt w j
  let no := Exit.neg (Seal.Regular.target l)
  let d := Inputs.pick ctx xs no
  let c := Join.aligned w ctx xs cs no
  let m := Inputs.pick ctx xs (joinCode 1 j l)
  Offer.command k (header g).budget log shelf X y d c m origin (Generate.decode reg)

def layout (k : Nat) : Term 11 :=
  resume k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def values (g reg w ctx xs cs log shelf j l origin : Term n) : Fin 11 → Term n :=
  Fin.cases g (Fin.cases reg (Fin.cases w (Fin.cases ctx (Fin.cases xs (Fin.cases cs (Fin.cases log (Fin.cases shelf (Fin.cases j (Fin.cases l (Fin.cases origin (Fin.elim0)))))))))))

set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 400 in
theorem inst (k : Nat) (g reg w ctx xs cs log shelf j l origin : Term n) :
    (layout k).subst (values g reg w ctx xs cs log shelf j l origin) =
      resume k g reg w ctx xs cs log shelf j l origin := by
  simp only [layout,resume,Offer.command,Facts.pt,Join.aligned,ProofTree.Context.owner,Synthesis.request,Control.callState,commandState,Path.pick,waiting,tagged,
    Refill.witness,Refill.argument,Refill.swappedTree,Refill.repack,Refill.pairTrees,Refill.negative,Seal.Regular.memberTree,
    Seal.Regular.goal,Seal.Regular.target,Seal.Regular.overlap,Seal.Regular.question,Seal.Regular.depsCtx,
    Seal.Regular.frame,Seal.Regular.stash,Seal.Regular.Gate.firstRep,val,
    Cutting.extended,Cutting.memo,Cutting.value,Cutting.cert,Cutting.ptr,
    Depth.atom,joinCode,evidencePair,Regular.candidate,Refill.payload,selectedKey,note,noteAt,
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

def argCode : Program 1 := Test.term (TreeScan.argument (.var 0))

def argEq (cell : Proof Δ (.eq x (Travel.Funding.terminal 20 b ctx))) :
    Proof Δ (.eq (.unary argCode x) b) := by
  have e := Test.termEq (Δ := Δ) (Fin.cases x Fin.elim0 : Fin 1 → Term n) (TreeScan.argument (.var 0))
  simp only [TreeScan.argument,TreeScan.instr,TreeScan.fields,tl,hd,Term.subst_unary,Term.subst] at e
  exact e.eqTrans (Initial.arg cell)

def selectors : Arguments 3 11 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let data := R queuePart
  let q := R data
  let frame := R (R q)
  let rows := R frame
  let tail := R rows
  let args := argCode.apply₁ (R (L (R q)))
  .cons (.proj 2) (.cons (L data) (.cons (L frame) (.cons (L (L rows)) (.cons (R (L rows))
    (.cons (L tail) (.cons (L (R tail)) (.cons (R (R tail)) (.cons (L args) (.cons (R args)
    (.cons q .nil))))))))))

def program (k : Nat) : Program 3 := .comp (Test.term (layout k)) selectors

def read (k : Nat) (i v g reg pc w xs cs log shelf : Term n)
    (cell : Proof Δ (.eq x (Travel.Funding.terminal 20 (pair j l) ctx))) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (program k) i (pair v (tagged 16 (pair reg q))) g)
      (resume k g reg w ctx xs cs log shelf j l q)) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  let t := tagged 16 (pair reg q)
  let σ := Generate.triple i (pair v t) g
  have e := Test.termEq (Δ := Δ) (values g reg w ctx xs cs log shelf j l q) (layout k)
  rw [inst] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (layout k)) (xs := argumentTerms σ selectors)
    (.equation (.comp _ selectors σ)) ?_
  have entry := queueEq (Δ := Δ) i g (Proof.refl (pair v t))
  have data := (unaryComp .rightCode _ σ entry).eqTrans (pairFields.right _ _)
  have origin := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have base := (unaryComp .rightCode _ σ origin).eqTrans (pairFields.right _ _)
  have loc := (unaryComp .leftCode _ σ base).eqTrans (pairFields.left _ _)
  have word := (unaryComp .rightCode _ σ loc).eqTrans (pairFields.right _ _)
  have args := (unaryComp argCode _ σ word).eqTrans (argEq cell)
  have frame := (unaryComp .rightCode _ σ base).eqTrans (pairFields.right _ _)
  have rows := (unaryComp .rightCode _ σ frame).eqTrans (pairFields.right _ _)
  have inputs := (unaryComp .leftCode _ σ rows).eqTrans (pairFields.left _ _)
  have tail := (unaryComp .rightCode _ σ rows).eqTrans (pairFields.right _ _)
  have book := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  exact consEq (.equation (.proj 2 σ))
    (consEq ((unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ frame).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ inputs).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ inputs).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ tail).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ book).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ book).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ args).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ args).eqTrans (pairFields.right _ _))
    (consEq origin (fun j => Fin.elim0 j)))))))))))

end Resume
end Initial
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
