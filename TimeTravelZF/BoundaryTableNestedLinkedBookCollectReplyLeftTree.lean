import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftSelect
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

def protectedTree (k : Nat) (p b y f x c : Term n) :=
  Parametric.valid ReserveCheck.test .zero .zero (snapshot k p b) .zero y f x c

def unroll (v q : Term n) (ok : Proof Δ (protectedTree k p b y f x c)) :
    Proof Δ (.eq (Nested.Right.run k v q c) (Nested.Right.assemble k v q f x y (Cert.pointer c)
      (Nested.Right.run k v q (lhs c)) (Nested.Right.run k v q (rhs c)))) := by
  let σ := TreeScan.input c (.binary (paramTable (Nested.Right.step k)) c (pair v q)) (pair v q)
  let terms := fun i => Test.term (Nested.Right.sources i)
  let args := Nested.Right.slotsAt v q f x y (Cert.pointer c) (Nested.Right.run k v q (lhs c)) (Nested.Right.run k v q (rhs c))
  have shape := Proof.conjLeft ok
  have head := (mapOne .leftCode (mapOne .pred shape)).eqTrans (headEq _ _)
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have parts : ∀ i, Proof Δ (.eq (argumentTerms σ (Test.pack terms) i) (args i)) := by
    intro i
    rw [Test.unpack]
    refine Proof.eqTrans (Test.termEq σ (Nested.Right.sources i)) ?_
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i =>
      Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i =>
      Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.elim0 i) i) i) i) i) i) i) i) i
    all_goals simp only [Nested.Right.sources,Nested.Right.slotsAt,form,proofAt,owner,Cert.pointer,details,lhs,rhs,
      hd,tl,fst,snd,Term.subst_ternary,Term.subst_unary,Term.subst,Fin.cases_zero,Fin.cases_succ]
    · exact pairFields.left _ _
    · exact pairFields.right _ _
    · exact Annotation.head head
    · exact Annotation.head (Annotation.tail head)
    · exact Parametric.ownerEq ok
    · exact .refl _
    · exact paramRead (Nested.Right.step k) (pair v q) left
    · exact paramRead (Nested.Right.step k) (pair v q) right
  have inst := Test.termEq (Δ := Δ) args (Nested.Right.blueprint k)
  unfold args at inst
  rw [Nested.Right.substitute] at inst
  exact (courseEquation (Nested.Right.step k) c (pair v q)).eqTrans
    ((Proof.replaceArgs (f := Test.term (Nested.Right.blueprint k))
      (.equation (.comp _ (Test.pack terms) σ)) parts).eqTrans inst)

def targetTree (k : Nat) (p b v y f c : Term n) :=
  protectedTree k p b (Nested.Right.moved k v y) f (proofAt c) c

def subtrees (k : Nat) (p b v y f x a b' : Term n) :=
  let good := targetTree k p b v
  Formula.conj (.imp (.eq (hd f) (.numeral 9))
      (.conj (good y (lhs f) a) (good y (rhs f) b')))
    (.conj (.imp (.eq (hd f) (.numeral 10)) (good (Env.extended false y (lhs x)) (tl f) a))
      (.imp (.eq (hd f) (.numeral 11)) (good (Env.extended true y (lhs x)) (tl f) a)))

def rebuild (a d pivot h z v i j : Term n)
    (old : Proof Δ (protectedTree k p b y f x c))
    (kids : Proof Δ (subtrees k p (Merge.output k v b (Travel.fields a d pivot h z)) v y f x i j)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (protectedTree k p (Merge.output k v b q) (Nested.Right.moved k v y) f
      (Nested.Right.copiedValue k v f x (Cert.pointer c) i j)
      (Nested.Right.assemble k v q f x y (Cert.pointer c) i j)) := by
  refine Parametric.make (.conjIntro (ReserveCheck.give _ _ (ReserveCheck.copy _ _ _ (ReserveCheck.take (Parametric.active old))))
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have tag : Proof (P :: Δ) P := assumeEq
    have body := Proof.impElim (.conjLeft (PRA.under P kids)) tag
    have child := Path.paired tag i j
    have parts := Nested.Right.partsOf (Nested.Right.pairedValue k v x (Cert.pointer c) i j tag)
    exact .conjIntro (.conjLeft parts) (.conjIntro
      (Parametric.changeCert (.conjLeft child) (Parametric.relabel (.refl _) (.refl _)
        (Proof.conjLeft (Proof.conjRight parts)).symmEq (.conjLeft body)))
      (Parametric.changeCert (.conjRight child) (Parametric.relabel (.refl _) (.refl _)
        (Proof.conjRight (Proof.conjRight parts)).symmEq (.conjRight body))))
  · let P := Formula.eq (hd f) (.numeral 10)
    have tag : Proof (P :: Δ) P := assumeEq
    have body := Proof.impElim (.conjLeft (.conjRight (PRA.under P kids))) tag
    have parts := Nested.Right.partsOf (Nested.Right.objectValue k v x (Cert.pointer c) i j tag)
    have e := Proof.conjLeft (Proof.conjRight parts)
    have src := Proof.impElim (.conjLeft (.conjRight (.conjRight (Parametric.read (PRA.under P old))))) tag
    have self := carryAgreement (archive k p) v a d pivot h z (Proof.conjLeft (Proof.conjRight src))
    have frameEq := (moveExt (Δ := P :: Δ) false k v y (lhs x)).eqTrans
      (mapTwo (extendFrame false) (.refl _) e.symmEq)
    exact .conjIntro (.conjLeft parts) (.conjIntro (Occurrence.transport e.symmEq e.symmEq self)
      (Parametric.changeCert (.conjLeft (Path.obj tag i j)) (Parametric.relabel frameEq (.refl _)
        (Proof.conjRight (Proof.conjRight parts)).symmEq body)))
  · let P := Formula.eq (hd f) (.numeral 11)
    have tag : Proof (P :: Δ) P := assumeEq
    have body := Proof.impElim (.conjRight (.conjRight (PRA.under P kids))) tag
    have parts := Nested.Right.partsOf (Nested.Right.numberValue k v x (Cert.pointer c) i j tag)
    have e := Proof.conjLeft (Proof.conjRight parts)
    have frameEq := (moveExt (Δ := P :: Δ) true k v y (lhs x)).eqTrans
      (mapTwo (extendFrame true) (.refl _) e.symmEq)
    exact .conjIntro (.conjLeft parts)
      (Parametric.changeCert (.conjLeft (Path.num tag i j)) (Parametric.relabel frameEq (.refl _)
        (Proof.conjRight (Proof.conjRight parts)).symmEq body))

def stepAt (a d pivot h z v : Term n)
    (old : Proof Δ (protectedTree k p b y f x c))
    (kids : Proof Δ (subtrees k p (Merge.output k v b (Travel.fields a d pivot h z)) v y f x (Nested.Right.run k v (Travel.fields a d pivot h z) (lhs c))
      (Nested.Right.run k v (Travel.fields a d pivot h z) (rhs c)))) :
    let q := Travel.fields a d pivot h z
    Proof Δ (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c)) := by
  let q := Travel.fields a d pivot h z
  have ok := Parametric.changeCert (unroll v q old)
    (rebuild a d pivot h z v _ _ old kids)
  have head := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact Parametric.relabel (.refl _) (.refl _) (Annotation.head (Annotation.tail head)).symmEq ok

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
