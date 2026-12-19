import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossBirth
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
namespace Check
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Transport
open Nested.Right
open Annotation (consEq)
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (pointer details)
open ProofTree.Path (pick gap useLeft useRight)

def protectedTree (k : Nat) (p b y f x c : Term n) :=
  Parametric.valid (Check.test k) .zero .zero (snapshot k p b) .zero y f x c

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
  refine Parametric.make (.conjIntro (Check.give _ _ (Check.copy _ _ _ (Check.take (Parametric.active old))))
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


namespace Transport
open Nested.Right
open Annotation (consEq)
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (pointer details)
open ProofTree.Path (pick gap useLeft useRight)

def extendTree (ih : Proof Δ (prior k p b v (Travel.fields a d pivot h z) c))
    (old : Proof Δ (protectedTree k p b y f x c)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have ops := Proof.conjRight (Parametric.read old)
  refine stepAt a d pivot h z v old
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.conjRight (Proof.impElim (.conjLeft (PRA.under P ops)) assumeEq)
    exact .conjIntro
      (childAt (PRA.under P ih) (PRA.under P left) (.conjLeft kids))
      (childAt (PRA.under P ih) (PRA.under P right) (.conjRight kids))
  · let P := Formula.eq (hd f) (.numeral 10)
    have child := Proof.impElim (.conjLeft (.conjRight (PRA.under P ops))) assumeEq
    exact childAt (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight child))
  · let P := Formula.eq (hd f) (.numeral 11)
    have child := Proof.impElim (.conjRight (.conjRight (PRA.under P ops))) assumeEq
    exact childAt (PRA.under P ih) (PRA.under P left) (.conjRight child)

def advanceScan (ih : Proof Δ (prior k p b v (Travel.fields a d pivot h z) i)) :
    Proof Δ (prior k p b v (Travel.fields a d pivot h z) (.unary .succ i)) := by
  let q := Travel.fields a d pivot h z
  let P := protectedTree k p b (owner i) (form i) (proofAt i) i
  have src : Proof (P :: Δ) P := .logical (.premise .zero)
  have lawAt : Proof Δ (claim k p b v q i) :=
    .impIntro (extendTree (PRA.under P ih) src)
  rw [← substClaim] at lawAt
  exact (Inputs.yes ((scanEq _ _ _ _ _ _).eqTrans ((Test.correct _ (isFree k)).give lawAt))).eqTrans ih

def completeScan (k : Nat) (p b v a d pivot h z i : Term n) :
    Proof Δ (prior k p b v (Travel.fields a d pivot h z) i) := by
  let e := ProofTree.config p b v (Travel.fields a d pivot h z)
  let A := Inputs.passes (scan k) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (scan k) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = ProofTree.config (rise p) (rise b)
          (rise v) (Travel.fields (rise a) (rise d) (rise pivot) (rise h) (rise z)) := by
        simp only [e,ProofTree.config,Travel.fields,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advanceScan (i := .var 0) assumeEq)
  unfold prior Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok

def copyTree (v a d pivot h z : Term n)
    (old : Proof Δ (protectedTree k p b y f x c)) :
    let q := Travel.fields a d pivot h z
    Proof Δ (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c)) :=
  childAt (completeScan k p b v a d pivot h z (.unary .succ c)) (withinSelf _) old


def copyLaw (k : Nat) (p b v a d pivot h z y f x c : Term n) :=
  let q := Travel.fields a d pivot h z
  Formula.imp (protectedTree k p b y f x c)
    (targetTree k p (Merge.output k v b q) v y f (Nested.Right.run k v q c))

def copyTreeInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (copyLaw k (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (copyTree _ _ _ _ _ _ (.logical (.premise .zero)))

end Transport

end Check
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
