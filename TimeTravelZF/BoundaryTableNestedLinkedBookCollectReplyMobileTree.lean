import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyAtomic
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
namespace Tree

def check (k : Nat) (labels tape bound s y f x i j : Term n) :=
  Formula.conj (MobilePair.entry k labels tape bound s y f x)
    (.conj (.imp (.eq (hd f) (.numeral 9)) (.conj (.eq i .one) (.eq j .one)))
      (.conj (.imp (.eq (hd f) (.numeral 10)) (.eq i .one))
        (.imp (.eq (hd f) (.numeral 11)) (.eq i .one))))

def schema (k : Nat) : Formula 9 := check k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
set_option maxHeartbeats 2000000 in
theorem free (k : Nat) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 2400000 in
theorem inst (k : Nat) (labels tape bound s y f x i j : Term n) :
    (schema k).subst (Seal.Tree.vals labels tape bound s y f x i j) = check k labels tape bound s y f x i j := by
  have num (j : Nat) (σ : Fin 9 → Term n) : (Term.numeral j).subst σ = Term.numeral j := by
    induction j with
    | zero => exact Term.subst_zero _
    | succ j ih => simp only [Term.numeral,Term.subst_unary,ih]
  simp only [num,schema,Seal.Tree.vals,check,MobilePair.entry,strong,ordinary,Seal.check,Seal.loc,Seal.images,Seal.atImage,
    Seal.ticket,Seal.record,Seal.content,Env.frozen,Travel.slot,Travel.stamp,Travel.history,Travel.snoc,
    Travel.Agreement.image,boundedSame,Travel.graph,mem,Facts.pt,Env.obj,Env.get,Ledger.flagAt,Ledger.nameAt,Ledger.point,Ledger.timeAt,
    Internal.lower,Travel.Birth.count,dots,size,TreeScan.push,tagTerm,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.numeral,Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero]
  all_goals rfl

def step (k : Nat) : Program 3 := .comp (Test.code (schema k)) Seal.Tree.fields
def value (k : Nat) (labels tape bound s c : Term n) := Term.binary (paramCourse (step k)) c (pair (pair labels tape) (pair bound s))
def ok (k : Nat) (labels tape bound s c : Term n) := Formula.eq (value k labels tape bound s c) .one

def equation (k : Nat) (labels tape bound s f x y z a b : Term n) :
    Proof Δ (.eq (value k labels tape bound s (TreeScan.node (Cert.header f x y z) a b))
      (.app (Test.code (schema k)) (Seal.Tree.vals labels tape bound s y f x (value k labels tape bound s a) (value k labels tape bound s b)))) := by
  let h := Cert.header f x y z
  let i := TreeScan.node h a b
  let ys := TreeScan.input i (.binary (paramTable (step k)) i (pair (pair labels tape) (pair bound s))) (pair (pair labels tape) (pair bound s))
  have data : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have head := (Script.Scan.firstEq data).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have frame := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have kids := (moreEq data).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) A).eqTrans
    (paramRead (step k) (pair (pair labels tape) (pair bound s)) (leftSmaller h a b))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) B).eqTrans
    (paramRead (step k) (pair (pair labels tape) (pair bound s)) (rightSmaller h a b))
  refine (courseEquation (step k) i (pair (pair labels tape) (pair bound s))).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ys Seal.Tree.fields)
    (ys := Seal.Tree.vals labels tape bound s y f x (value k labels tape bound s a) (value k labels tape bound s b)) (.equation (.comp _ Seal.Tree.fields ys)) ?_
  have cfg : Proof Δ (.eq (.app (.proj 2) ys) (pair (pair labels tape) (pair bound s))) := .equation (.proj 2 ys)
  have l := (unaryComp .leftCode _ ys cfg).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys cfg).eqTrans (pairFields.right _ _)
  exact consEq ((unaryComp .leftCode _ ys l).eqTrans (pairFields.left _ _)) (consEq ((unaryComp .rightCode _ ys l).eqTrans (pairFields.right _ _)) (consEq ((unaryComp .leftCode _ ys r).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys r).eqTrans (pairFields.right _ _)) (consEq frame (consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
      (consEq ca (consEq cb (fun j => Fin.elim0 j)))))))))

def read (tree : Proof Δ (Parametric.valid ρ N p s log y f x c)) (guard : Proof Δ (ok k labels tape bound s c)) :
    Proof Δ (check k labels tape bound s y f x (value k labels tape bound s (lhs c)) (value k labels tape bound s (rhs c))) := by
  have e := (mapTwo (paramCourse (step k)) (Proof.conjLeft tree).symmEq (.refl (pair (pair labels tape) (pair bound s)))).eqTrans guard
  rw [← inst k]
  exact (Test.correct _ (free k)).take ((equation k _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def make (y z : Term n) (h : Proof Δ (check k labels tape bound s y f x (value k labels tape bound s a) (value k labels tape bound s b))) :
    Proof Δ (ok k labels tape bound s (TreeScan.node (Cert.header f x y z) a b)) := by
  rw [← inst k] at h
  exact (equation k _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give h)

end Tree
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
