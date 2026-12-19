import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftClash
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

open Collection.Service (modeCode modeEq)
namespace Queue

def answer (k : Nat) (v g args certs f log shelf origin : Term n) :=
  let z := selectedKey args certs f
  let N := (header g).budget
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  Synthesis.request (formulas z) (proofs k (Generate.decode v) z x c) (matrixAt z) log shelf origin

def fields : Arguments 3 8 :=
  let L := fun p : Program 3 => Program.leftCode.apply₁ p
  let R := fun p : Program 3 => Program.rightCode.apply₁ p
  let data := R (R (R (.proj 1)))
  let body := R (L data)
  let args := L (R body)
  let last := R (R body)
  .cons (R (.proj 0)) (.cons (.proj 2) (.cons (L args) (.cons (R args) (.cons (L body)
    (.cons (L last) (.cons (R last) (.cons (R data) .nil)))))))

def blueprint (k : Nat) : Term 8 :=
  answer k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def program (k : Nat) : Program 3 := .comp (Test.term (blueprint k)) fields

set_option linter.unusedSimpArgs false in
set_option pp.maxSteps 400 in
theorem substitute (k : Nat) (v g args certs f log shelf origin : Term n) :
    (blueprint k).subst (LaunchPair.values v g args certs f log shelf origin) =
      answer k v g args certs f log shelf origin := by
  simp only [blueprint,answer,Service.Least.Output.substRequest,formulas,proofs,Service.Least.two,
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
    Term.subst_binary,Term.subst_unary,Term.subst,LaunchPair.values,Fin.cases_zero]
  all_goals rfl

def execute (k : Nat) (i v u g args certs f log shelf origin : Term n) :
    Proof Δ (.eq (.ternary (program k) (pair i v) (pair u (Service.request v args certs f log shelf origin)) g)
      (answer k v g args certs f log shelf origin)) := by
  let q := Service.request v args certs f log shelf origin
  let σ := Generate.triple (pair i v) (pair u q) g
  have first : Proof Δ (.eq (.app (.proj 0) σ) (pair i v)) := .equation (.proj 0 σ)
  have value := (unaryComp .rightCode _ σ first).eqTrans (pairFields.right _ _)
  have src : Proof Δ (.eq (.app (.proj 1) σ) (pair u q)) := .equation (.proj 1 σ)
  have id := (unaryComp .rightCode _ σ src).eqTrans (pairFields.right _ _)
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
  have e := Test.termEq (Δ := Δ) (LaunchPair.values v g args certs f log shelf origin) (blueprint k)
  rw [substitute] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (blueprint k)) (xs := argumentTerms σ fields)
    (ys := LaunchPair.values v g args certs f log shelf origin) (.equation (.comp _ fields σ)) ?_
  exact Annotation.consEq value (Annotation.consEq (.equation (.proj 2 σ))
    (Annotation.consEq left (Annotation.consEq right (Annotation.consEq key (Annotation.consEq l
      (Annotation.consEq s (Annotation.consEq o (fun j => Fin.elim0 j))))))))

def route (k : Nat) (alternate : Program 3) := LaunchPair.next k (onThree (program k) alternate)

def reply (k : Nat) (alternate : Program 3) (i v u g log shelf origin : Term n)
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))) :
    Proof Δ (.eq (.ternary (Call.minReply k (route k alternate)) (pair i v)
        (pair u (Service.request v args certs f log shelf origin)) g)
      (answer k v g args certs f log shelf origin)) := by
  have tag := (modeEq v args certs f log shelf origin).eqTrans test
  exact (Service.Least.Routing.skipTwo (d := 0) _ _ _ _ _ tag).eqTrans
    ((Ticket.low _ _ _ _ _ tag).eqTrans ((selectThree _ _ _ _ _ tag).eqTrans (execute _ _ _ _ _ _ _ _ _ _ _)))

def written (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i args certs f log shelf origin : Term n) :=
  let g := SourceBudget.input k a
  let j := Term.unary .succ i
  let E := Service.emitAt k (Call.requestAt k (routeAt k other) rest)
  let D := Service.update k (Call.responseAt k (route k alternate) fallback)
  let pol := policyAt k init (routeAt k other) rest (route k alternate) fallback
  Formula.eq (Block.queued k init E D g (.unary .succ j))
    (answer k (Batch.Mixed.reg k pol g j) g args certs f log shelf origin)

def install
    (ok : Proof Δ (together k init other rest (route k alternate) fallback a i table log labels tape shelf args certs f origin))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))) :
    Proof Δ (written k init other rest alternate fallback a i args certs f log shelf origin) := by
  have arrivedAt := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have output := Proof.conjRight (Proof.conjRight arrivedAt)
  exact output.eqTrans (reply k alternate _ _ _ _ log shelf origin test)

def installLaw (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i table log labels tape shelf args certs f origin : Term n) :=
  Formula.imp (together k init other rest (route k alternate) fallback a i table log labels tape shelf args certs f origin)
    (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))
      (written k init other rest alternate fallback a i args certs f log shelf origin))

def installInPRA (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (installLaw k init other rest alternate fallback (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  apply Proof.impIntro
  exact install (n := 11) (k := k) (init := init) (other := other) (rest := rest) (alternate := alternate)
    (fallback := fallback) (a := .var 10) (i := .var 9) (table := .var 8) (log := .var 7) (labels := .var 6)
    (tape := .var 5) (shelf := .var 4) (args := .var 3) (certs := .var 2) (f := .var 1) (origin := .var 0)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Queue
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
