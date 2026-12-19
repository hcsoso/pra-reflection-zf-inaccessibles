import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyServices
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

namespace LaunchPair

def packet (k : Nat) (g v w x c log shelf origin : Term n) :=
  let src := Generate.decode v
  let m := pairProof k (header g).budget src.log (debit src.board)
    (lhs x) (Facts.pt w .zero) (pair (lhs (rhs (rhs x))) (lhs (rhs (lhs c))))
  let pos := Depth.atom (Env.extended false w (lhs x)) literalCode m
  Synthesis.request (Service.Least.two literalCode (Exit.neg literalCode))
    (Service.Least.two pos (rhs (rhs (lhs c)))) literalCode log shelf origin

def target (k : Nat) (g v args certs f log shelf origin : Term n) :=
  let N := (header g).budget
  packet k g v (ProofTree.Context.resume (note (selectedKey args certs f)))
    (ProofTree.Move.proofAt (liveTree k N args certs f)) (returnedTree k N args certs f)
    log shelf origin

def template (k : Nat) : Term 8 :=
  packet k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def values (g v w x c log shelf origin : Term n) : Fin 8 → Term n :=
  Fin.cases g (Fin.cases v (Fin.cases w (Fin.cases x (Fin.cases c (Fin.cases log
    (Fin.cases shelf (Fin.cases origin Fin.elim0)))))))

set_option maxHeartbeats 1200000 in
def packetEq (k : Nat) (g v w x c log shelf origin : Term n) :
    Proof Δ (.eq (.app (Test.term (template k)) (values g v w x c log shelf origin))
      (packet k g v w x c log shelf origin)) := by
  have e := Test.termEq (Δ := Δ) (values g v w x c log shelf origin) (template k)
  simp only [template,packet,Synthesis.request,Path.pick,waiting,Control.callState,
    Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback.control,tagTerm,
    tagged,selectedKey,Annotation.left,note,noteAt,Cert.pointer,Cert.details,Inputs.pick,Exit.pos,
    Env.get,Exit.neg,Service.Least.two,TreeScan.push,Depth.atom,TreeScan.node,Cert.header,
    Env.extended,literalCode,joinCode,pairProof,Seal.code,Seal.payload,Env.frozen,Facts.pt,Env.obj,
    Series.handle,width,Series.body,Series.stage,Series.flag,roofLabel,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,header,Generate.decode,debit,chargedBody,Target.body,Target.pair,parts,companions,
    charge,Command.pointer,controls,lhs,rhs,hd,tl,pair,fst,snd,Term.subst_one,Term.numeral,
    Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst] at e ⊢
  exact e

def fields (k : Nat) : Arguments 3 8 :=
  let L := fun p : Program 3 => Program.leftCode.apply₁ p
  let R := fun p : Program 3 => Program.rightCode.apply₁ p
  let H := fun p : Program 3 => L (Program.pred.apply₁ p)
  let q := R (R (Service.Regular.responseAt k))
  let data := R q
  let end₀ := R data
  .cons (.proj 2) (.cons (R (.proj 0)) (.cons (L q) (.cons (H (R (L data)))
    (.cons (H (L end₀)) (.cons (L (R end₀)) (.cons (R (R end₀))
      (.cons (R (R (R queuePart))) .nil)))))))

def program (k : Nat) : Program 3 := .comp (Test.term (template k)) (fields k)

set_option maxHeartbeats 1800000 in
def execute (k : Nat) (i v u g args certs f log shelf origin : Term n) :
    Proof Δ (.eq (.ternary (program k) (pair i v)
      (pair u (Service.request v args certs f log shelf origin)) g)
      (target k g v args certs f log shelf origin)) := by
  let q := Service.request v args certs f log shelf origin
  let σ := Generate.triple (pair i v) (pair u q) g
  have first : Proof Δ (.eq (.app (.proj 0) σ) (pair i v)) := .equation (.proj 0 σ)
  have board := (unaryComp .rightCode _ σ first).eqTrans (pairFields.right _ _)
  have r := Service.Regular.responseEq (Δ := Δ) k (pair i v) u g v args certs f log shelf origin
  have sel := (unaryComp .rightCode _ σ r).eqTrans (pairFields.right _ _)
  have env := (unaryComp .rightCode _ σ sel).eqTrans (pairFields.right _ _)
  have w₀ := (unaryComp .leftCode _ σ env).eqTrans (pairFields.left _ _)
  have data := (unaryComp .rightCode _ σ env).eqTrans (pairFields.right _ _)
  have ar := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have xs₀ := (unaryComp .rightCode _ σ ar).eqTrans (pairFields.right _ _)
  have x₀ := (unaryComp .leftCode _ σ (unaryComp .pred _ σ xs₀)).eqTrans (headEq _ _)
  have last := (unaryComp .rightCode _ σ data).eqTrans (pairFields.right _ _)
  have cs₀ := (unaryComp .leftCode _ σ last).eqTrans (pairFields.left _ _)
  have c₀ := (unaryComp .leftCode _ σ (unaryComp .pred _ σ cs₀)).eqTrans (headEq _ _)
  have both := (unaryComp .rightCode _ σ last).eqTrans (pairFields.right _ _)
  have l₀ := (unaryComp .leftCode _ σ both).eqTrans (pairFields.left _ _)
  have s₀ := (unaryComp .rightCode _ σ both).eqTrans (pairFields.right _ _)
  have code := queueEq (Δ := Δ) (pair i v) g (Proof.refl (pair u q))
  have cell := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have tail := (unaryComp .rightCode _ σ cell).eqTrans (pairFields.right _ _)
  have o₀ := (unaryComp .rightCode _ σ tail).eqTrans (pairFields.right _ _)
  let N := (header g).budget
  let w := ProofTree.Context.resume (note (selectedKey args certs f))
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  refine Proof.eqTrans ?_ (packetEq k g v w x c log shelf origin)
  refine Proof.replaceArgs (f := Test.term (template k)) (xs := argumentTerms σ (fields k))
    (ys := values g v w x c log shelf origin) (.equation (.comp _ (fields k) σ)) ?_
  exact consEq (.equation (.proj 2 σ)) (consEq board (consEq w₀ (consEq x₀
    (consEq c₀ (consEq l₀ (consEq s₀ (consEq o₀ (fun j => Fin.elim0 j))))))))

end LaunchPair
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
