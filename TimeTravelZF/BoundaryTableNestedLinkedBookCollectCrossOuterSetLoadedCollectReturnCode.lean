import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnRecords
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

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


namespace Next

def answer (k : Nat) (v g args certs f log shelf origin : Term n) :=
  let z := selectedKey args certs f
  let N := (header g).budget
  let x := valueAt k N args certs f
  let c := returnedTree k N args certs f
  let t := ProofTree.Context.resume (note z)
  let src := Generate.decode v
  Synthesis.request context (certsAt k N src.log src.board t x c) (form (rawAnswer 0 1 2)) log shelf origin

def fields : Arguments 3 8 :=
  let L := fun p : Program 3 => Program.leftCode.apply₁ p
  let R := fun p : Program 3 => Program.rightCode.apply₁ p
  let outer := R (R (.proj 1))
  let data := R (R (R outer))
  let body := R (L data)
  let args := L (R body)
  let last := R (R body)
  .cons (L (L outer)) (.cons (.proj 2) (.cons (L args) (.cons (R args) (.cons (L body)
    (.cons (L last) (.cons (R last) (.cons (R data) .nil)))))))

def blueprint (k : Nat) : Term 8 :=
  answer k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def program (k : Nat) : Program 3 := .comp (Test.term (blueprint k)) fields

set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 200 in
theorem substitute (k : Nat) (v g args certs f log shelf origin : Term n) :
    (blueprint k).subst (Permit.Output.values v g args certs f log shelf origin) =
      answer k v g args certs f log shelf origin := by
  simp only [blueprint,answer,Service.Least.Output.substRequest,context,certsAt,Service.Least.two,
    positive,refutation,copyAt,recipient,params,negative,pointX,pointY,failCert,certGraph,witnessGraph,graphItem,
    memberItem,graphFrame,Answer.member,Seal.Back.roofFormula,Depth.atom,TreeScan.node,Cert.header,
    evidencePair,atomic,Item.bothAt,Item.packAt,pairTree,objectTree,ClosedUse.form,valueAt,pt,
    rep,prior,tick,Command.atDot,Return.tick,travelData,keyRecord,Return.marker,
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
    Term.subst_binary,Term.subst_unary,Term.subst,Permit.Output.values,Service.Least.Output.values,Fin.cases_zero]
  all_goals rfl

def execute (k : Nat) (i v u g args certs f log shelf origin : Term n) :
    Proof Δ (.eq (.ternary (program k) i (pair u (tagged 18 (pair (pair v .zero) (Service.request v args certs f log shelf origin)))) g)
      (answer k v g args certs f log shelf origin)) := by
  let q := Service.request v args certs f log shelf origin
  let row := pair u (tagged 18 (pair (pair v .zero) q))
  let σ := Generate.triple i row g
  have src : Proof Δ (.eq (.app (.proj 1) σ) row) := .equation (.proj 1 σ)
  have tag := (unaryComp .rightCode _ σ src).eqTrans (pairFields.right _ _)
  have outer := (unaryComp .rightCode _ σ tag).eqTrans (pairFields.right _ _)
  have prev := (unaryComp .leftCode _ σ outer).eqTrans (pairFields.left _ _)
  have value := (unaryComp .leftCode _ σ prev).eqTrans (pairFields.left _ _)
  have id := (unaryComp .rightCode _ σ outer).eqTrans (pairFields.right _ _)
  have code := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have key := (unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _)
  have kids := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have args₀ := (unaryComp .leftCode _ σ kids).eqTrans (pairFields.left _ _)
  have left := (unaryComp .leftCode _ σ args₀).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ σ args₀).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ σ kids).eqTrans (pairFields.right _ _)
  have l := (unaryComp .leftCode _ σ tail).eqTrans (pairFields.left _ _)
  have s := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  have o := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have e := Test.termEq (Δ := Δ) (Permit.Output.values v g args certs f log shelf origin) (blueprint k)
  rw [substitute] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (blueprint k)) (xs := argumentTerms σ fields)
    (ys := Permit.Output.values v g args certs f log shelf origin) (.equation (.comp _ fields σ)) ?_
  exact Annotation.consEq value (Annotation.consEq (.equation (.proj 2 σ))
    (Annotation.consEq left (Annotation.consEq right (Annotation.consEq key (Annotation.consEq l
      (Annotation.consEq s (Annotation.consEq o (fun j => Fin.elim0 j))))))))


end Next
end CounterReturn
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
