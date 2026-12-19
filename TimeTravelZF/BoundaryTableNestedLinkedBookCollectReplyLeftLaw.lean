import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftTree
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

namespace ReserveCheck
namespace Transport
open Nested.Right
open Annotation (consEq)
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (pointer details)
open ProofTree.Path (pick gap useLeft useRight)


def claim (k : Nat) (p b v q c : Term n) :=
  Formula.imp (protectedTree k p b (owner c) (form c) (proofAt c) c)
    (targetTree k p (Merge.output k v b q) v (owner c) (form c) (Nested.Right.run k v q c))

def formula (k : Nat) : Formula 5 := claim k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def inputAt (p b v q c : Term n) : Fin 5 → Term n :=
  Fin.cases p (Fin.cases b (Fin.cases v (Fin.cases q (Fin.cases c Fin.elim0))))

theorem isFree (k : Nat) : QuantifierFree (formula k) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))

theorem substClaim (k : Nat) (p b v q c : Term n) :
    (formula k).subst (inputAt p b v q c) = claim k p b v q c := by
  simp only [formula,claim,targetTree,protectedTree,Parametric.valid,ProofTree.child,ProofTree.stamp,
    Cert.header,Cert.pointer,details,TreeScan.node,Parametric.value,ProofTree.config,
    snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,
    mapped,Grid.indices,width,parts,controls,owner,form,proofAt,Nested.Right.run,Nested.Right.moved,Env.packed,Env.obj,Env.nums,
    translated,Merge.count,size,Merge.output,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def columns : Arguments 2 5 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let t : Program 2 := .proj 1
  .cons (L t) (.cons (L (R t)) (.cons (L (R (R t))) (.cons (R (R (R t))) (.cons (.proj 0) .nil))))

def scan (k : Nat) : Program 2 := .comp (Test.code (formula k)) columns
def prior (k : Nat) (p b v q i : Term n) :=
  Inputs.passes (scan k) i (ProofTree.config p b v q)

def scanEq (k : Nat) (p b v q c : Term n) :
    Proof Δ (.eq (.binary (scan k) c (ProofTree.config p b v q))
      (.app (Test.code (formula k)) (inputAt p b v q c))) := by
  let ts := Path.binaryArgs c (ProofTree.config p b v q)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (ProofTree.config p b v q)) := .equation (.proj 1 ts)
  refine Proof.replaceArgs (f := Test.code (formula k)) (xs := argumentTerms ts columns)
    (ys := inputAt p b v q c) (.equation (.comp _ columns ts)) ?_
  exact consEq (Path.Copy.L e) (consEq (Path.Copy.L (Path.Copy.R e))
    (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R e))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R e)))
      (consEq a (fun j => Fin.elim0 j)))))

def childAt (ih : Proof Δ (prior k p b v q i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c)))
    (old : Proof Δ (protectedTree k p b y f x c)) :
    Proof Δ (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c)) := by
  have hit := (Test.correct _ (isFree k)).take
    ((scanEq k p b v q c).symmEq.eqTrans (Inputs.read ih lt))
  rw [substClaim] at hit
  have head := (mapOne .leftCode (mapOne .pred (Proof.conjLeft old))).eqTrans (headEq _ _)
  have fEq := Annotation.head head
  have yEq := Parametric.ownerEq old
  have copied := Proof.impElim hit (Parametric.canonical old)
  have t := mapOne .rightCode yEq
  have u := mapOne .rightCode t
  have h := mapOne bindings yEq
  exact Parametric.relabel (mapTwo .pairCode (mapOne .leftCode yEq)
    (mapTwo .pairCode (mapOne .leftCode t) (mapTwo .pairCode (mapOne .leftCode u)
    (mapTwo .pairCode (mapTwo (Machine.Trip.slots k) (mapOne .leftCode h) (.refl _))
      (mapOne .rightCode h))))) fEq (.refl _) copied

end Transport
end ReserveCheck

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
