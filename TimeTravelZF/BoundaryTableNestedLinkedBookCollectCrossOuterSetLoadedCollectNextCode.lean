import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectTicket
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

namespace LocalPair
open Path.Retain
variable {level₀ : Term n}

open TreeScan.ClosedUse (form)
variable {args vals certs origin : Term n} {fallback : Program 3}



open Path.Retain
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6500

def answerCode (k : Nat) (v u g args certs f log shelf origin : Term n) :=
  let N := (header g).budget
  let t := note (selectedKey args certs f)
  let w := receiverFrame t (valueAt k N args certs f)
  let c := Shelf.returnedTree k N args certs f
  let src := Generate.decode v
  let old := Generate.decode u
  let q := Series.handle k N old.log (debit old.board) (pt (ProofTree.Context.resume t) .one) 1
  let y := Env.extended false w q
  tagged 18 (Synthesis.request context (certsAt k N log w q c src) goal
    (journal k N log y src) (snoc shelf .zero) origin)

def layout (k : Nat) : Term 9 :=
  answerCode k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

def selectors : Arguments 3 9 := .cons regPart Permit.Output.selectors
def values (v u g args certs f log shelf origin : Term n) : Fin 9 → Term n :=
  Fin.cases v (Permit.Output.values u g args certs f log shelf origin)

theorem inst (k : Nat) (v u g args certs f log shelf origin : Term n) :
    (layout k).subst (values v u g args certs f log shelf origin) =
      answerCode k v u g args certs f log shelf origin := by
  simp only [layout,answerCode,values,tagged,pt,boundItem,Callback.source,counterBody,Aux.Boundary.rawQ,context,goal,question,frameAt,certsAt,item,journal,firstPage,Callback.logAt,Callback.itemAt,Callback.index,entryAt,logged,Loaded.stamp,Loaded.pointer,denialTree,field,Service.Least.Initial.memo,Service.Least.Initial.token,Service.Least.Initial.newLog,Service.Least.Output.substRequest,Service.Least.two,nextCtx,nextCerts,goalAt,valueAt,receiverFrame,proofOfRoof,Item.bothAt,Item.packAt,pairTree,objectTree,atomic,orderAtom,roofItem,Depth.atom,Cert.Vault.pathArg,joinCode,ClosedUse.form,evidencePair,TreeScan.node,Cert.header,Exit.neg,TreeScan.push,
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
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Permit.Output.values,Fin.cases_zero,Service.Least.Output.values]
  all_goals rfl

def replyCode (k : Nat) : Program 3 := .comp (Test.term (layout k)) selectors

def read (k : Nat) (i v g u args certs f log shelf origin : Term n) :
    let req := Service.request u args certs f log shelf origin
    let q := req
    Proof Δ (.eq (.ternary (replyCode k) i (pair v q) g) (answerCode k v u g args certs f log shelf origin)) := by
  let req := Service.request u args certs f log shelf origin
  let q := req
  let σ := Generate.triple i (pair v q) g
  have e := Test.termEq (Δ := Δ) (values v u g args certs f log shelf origin) (layout k)
  rw [inst] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (layout k)) (xs := argumentTerms σ selectors)
    (.equation (.comp _ selectors σ)) ?_
  have entry := queueEq (Δ := Δ) i g (Proof.refl (pair v q))
  have data := (unaryComp .rightCode _ σ entry).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have children := (unaryComp .leftCode _ σ tail).eqTrans (pairFields.left _ _)
  have book := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  refine consEq (regEq i g (.refl _)) ?_
  exact consEq ((unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _))
    (consEq (.equation (.proj 2 σ))
    (consEq ((unaryComp .leftCode _ σ children).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ children).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ σ book).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ σ book).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ σ info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))))))


end LocalPair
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
