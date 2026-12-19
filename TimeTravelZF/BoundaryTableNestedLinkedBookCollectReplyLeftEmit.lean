import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftRun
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

def payloadAt (k : Nat) (v g args certs f : Term n) :=
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  Batch.Mixed.original (request k (Generate.decode v) z x)

def fields : Arguments 3 5 :=
  let L := fun p : Program 3 => Program.leftCode.apply₁ p
  let R := fun p : Program 3 => Program.rightCode.apply₁ p
  let body := R (L (R (R (R (.proj 1)))))
  let args := L (R body)
  .cons (L (.proj 1)) (.cons (.proj 2) (.cons (L args) (.cons (R args) (.cons (L body) .nil))))

def blueprint (k : Nat) : Term 5 := payloadAt k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def emitTripAt (k : Nat) : Program 3 := .comp (Test.term (blueprint k)) fields
def values (v g args certs f : Term n) : Fin 5 → Term n :=
  Fin.cases v (Fin.cases g (Fin.cases args (Fin.cases certs (Fin.cases f Fin.elim0))))

theorem substitute (k : Nat) (v g args certs f : Term n) :
    (blueprint k).subst (values v g args certs f) = payloadAt k v g args certs f := by
  simp only [blueprint,payloadAt,request,Generate.decode,header,selectedKey,note,noteAt,Cert.pointer,Cert.details,
    Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,Annotation.frame,hd,Term.numeral,Term.subst_zero,fst,snd,
    ProofTree.Move.proofAt,liveTree,Nested.Right.run,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,markDot,
    Annotation.origin,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,Travel.fields,dot,Grid.indices,
    Batch.Mixed.original,Batch.Mixed.delegate,Batch.ordinary,issueTravel,travelTicket,Command.ticket,nine,
    Command.atDot,Command.atIndex,Return.tick,Return.history,Sequence.Journey.addr,Seal.Match.pivot,
    lhs,rhs,tl,rep,Env.obj,pair,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def emitEq (k : Nat) (i v g u args certs f log shelf origin : Term n) :
    Proof Δ (.eq (.ternary (emitTripAt k) i (pair v (Service.request u args certs f log shelf origin)) g)
      (payloadAt k v g args certs f)) := by
  let q := Service.request u args certs f log shelf origin
  let σ := Generate.triple i (pair v q) g
  have src : Proof Δ (.eq (.app (.proj 1) σ) (pair v q)) := .equation (.proj 1 σ)
  have value := (unaryComp .leftCode _ σ src).eqTrans (pairFields.left _ _)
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
  have e := Test.termEq (Δ := Δ) (values v g args certs f) (blueprint k)
  rw [substitute] at e
  refine Proof.eqTrans ?_ e
  refine Proof.replaceArgs (f := Test.term (blueprint k)) (xs := argumentTerms σ fields)
    (ys := values v g args certs f) (.equation (.comp _ fields σ)) ?_
  exact Annotation.consEq value (Annotation.consEq (.equation (.proj 2 σ))
    (Annotation.consEq left (Annotation.consEq right (Annotation.consEq key (fun j => Fin.elim0 j)))))

def onThree (yes no : Program 3) :=
  let two := Program.pred.apply₁ (Program.pred.apply₁ (modeCode.apply₁ queuePart))
  Program.ifZero.apply₃ two no (Program.ifZero.apply₃ Ticket.third yes no)

def selectThree (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 3))) :
    Proof Δ (.eq (.ternary (onThree yes no) i (pair v q) g) (.ternary yes i (pair v q) g)) := by
  let σ := Generate.triple i (pair v q) g
  have h := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans test
  have a := (unaryComp .pred _ σ h).eqTrans (predSucc (.numeral 2))
  have b := (unaryComp .pred _ σ a).eqTrans (predSucc .one)
  have tail := ternaryComp .ifZero Ticket.third yes no σ (Ticket.reduce (d := 0) i v g test) (.refl _) (.refl _)
  exact (ternaryComp .ifZero _ no _ σ b (.refl _) tail).eqTrans
    ((succBranch _ _ _).eqTrans (zeroBranch _ _))

def routeAt (k : Nat) (other : Program 3) := Ticket.route (onThree (emitTripAt k) other)

def send (k : Nat) (other : Program 3) (i v g u log shelf origin : Term n)
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))) :
    Proof Δ (.eq (.ternary (Call.minEmit k (routeAt k other)) i
        (pair v (Service.request u args certs f log shelf origin)) g)
      (payloadAt k v g args certs f)) := by
  have tag := (modeEq u args certs f log shelf origin).eqTrans test
  exact (Service.Least.Routing.skipTwo (d := 0) _ _ _ _ _ tag).eqTrans
    ((Ticket.low _ _ _ _ _ tag).eqTrans ((selectThree _ _ _ _ _ tag).eqTrans (emitEq _ _ _ _ _ _ _ _ _ _ _)))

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
