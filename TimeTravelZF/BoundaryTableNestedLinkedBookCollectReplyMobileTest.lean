import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyMobileTree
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
namespace Transport
open Nested.Right
open Nested.Right.Carry (changeScope)
open ProofTree.Move (form proofAt)
open Cert (details)
open ProofTree.Path (useLeft useRight)
variable {cutoff : Term n}

def guard (k : Nat) (L tape cutoff s c : Term n) :=
  Formula.conj (TreeCheck.ok L s c) (MobilePair.Tree.ok k L tape cutoff s c)

def law (k : Nat) (L tape cutoff N table p b log bound v q c : Term n) :=
  Formula.imp (archived k N table p b log bound (owner c) (form c) (proofAt c) c)
    (.imp (Nested.Right.Carry.scope (owner c) (form c)) (.imp (guard k L tape cutoff (snapshot k p b) c)
      (guard k L tape cutoff (snapshot k p (Merge.output k v b q)) (Nested.Right.run k v q c))))

def schema (k : Nat) : Formula 12 :=
  law k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)

def values (L tape cutoff N table p b log bound v q c : Term n) : Fin 12 → Term n :=
  Fin.cases L (Fin.cases tape (Fin.cases cutoff (Fin.cases N (Fin.cases table (Fin.cases p (Fin.cases b (Fin.cases log (Fin.cases bound
    (Fin.cases v (Fin.cases q (Fin.cases c Fin.elim0)))))))))))

theorem free (k : Nat) : QuantifierFree (schema k) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))))

set_option maxHeartbeats 1200000 in
theorem inst (k : Nat) (L tape cutoff N table p b log bound v q c : Term n) :
    (schema k).subst (values L tape cutoff N table p b log bound v q c) = law k L tape cutoff N table p b log bound v q c := by
  simp only [schema,law,Nested.Right.Carry.scope,Joint.inScope,Joint.mask,Joint.probe,Joint.dots2,Joint.edges,TreeScan.push,ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,guard,MobilePair.Tree.ok,MobilePair.Tree.value,TreeCheck.ok,TreeCheck.value,archived,tree,Nested.world,Parametric.valid,ProofTree.child,ProofTree.stamp,
    Cert.header,Cert.pointer,details,TreeScan.node,Parametric.value,ProofTree.config,
    snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,
    mapped,Grid.indices,width,parts,controls,owner,form,proofAt,Nested.Right.run,Env.obj,
    Merge.output,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def params (L tape cutoff N table p b log bound v q : Term n) :=
  pair (pair L (pair tape cutoff)) (pair (ProofTree.config N table p b) (ProofTree.config log bound v q))

def fields : Arguments 2 12 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let t := L (R (.proj 1))
  let s := R (R (.proj 1))
  let w := L (.proj 1)
  .cons (L w) (.cons (L (R w)) (.cons (R (R w)) (.cons (L t) (.cons (L (R t)) (.cons (L (R (R t))) (.cons (R (R (R t)))
    (.cons (L s) (.cons (L (R s)) (.cons (L (R (R s))) (.cons (R (R (R s))) (.cons (.proj 0) .nil)))))))))))

def check (k : Nat) : Program 2 := .comp (Test.code (schema k)) fields

def below (k : Nat) (L tape cutoff N table p b log bound v q i : Term n) :=
  Inputs.passes (check k) i (params L tape cutoff N table p b log bound v q)

def checkEq (k : Nat) (L tape cutoff N table p b log bound v q c : Term n) :
    Proof Δ (.eq (.binary (check k) c (params L tape cutoff N table p b log bound v q))
      (.app (Test.code (schema k)) (values L tape cutoff N table p b log bound v q c))) := by
  let ts := Path.binaryArgs c (params L tape cutoff N table p b log bound v q)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (params L tape cutoff N table p b log bound v q)) := .equation (.proj 1 ts)
  have l := Path.Copy.L (Path.Copy.R e)
  have r := Path.Copy.R (Path.Copy.R e)
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts fields)
    (ys := values L tape cutoff N table p b log bound v q c) (.equation (.comp _ fields ts)) ?_
  have w := Path.Copy.L e
  exact consEq (Path.Copy.L w) (consEq (Path.Copy.L (Path.Copy.R w)) (consEq (Path.Copy.R (Path.Copy.R w)) (consEq (Path.Copy.L l) (consEq (Path.Copy.L (Path.Copy.R l)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R l))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R l)))
    (consEq (Path.Copy.L r) (consEq (Path.Copy.L (Path.Copy.R r)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R r))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R r)))
      (consEq a (fun j => Fin.elim0 j))))))))))))

def earlier (ih : Proof Δ (below k L tape cutoff N table p b log bound v q i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c)))
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (fit : Proof Δ (Nested.Right.Carry.scope y f)) (ok : Proof Δ (guard k L tape cutoff (snapshot k p b) c)) :
    Proof Δ (guard k L tape cutoff (snapshot k p (Merge.output k v b q)) (Nested.Right.run k v q c)) := by
  have hit := (Test.correct _ (free k)).take
    ((checkEq k L tape cutoff N table p b log bound v q c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at hit
  have head := (mapOne .leftCode (mapOne .pred (Proof.conjLeft old))).eqTrans (headEq _ _)
  have fit' := changeScope (w := owner c) (g := form c) (mapOne .leftCode (mapOne Aux.Replay.Numeric.bindings (Parametric.ownerEq old).symmEq)) (Annotation.head head).symmEq fit
  exact .impElim (.impElim (.impElim hit (Parametric.canonical old)) fit') ok

end Transport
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
