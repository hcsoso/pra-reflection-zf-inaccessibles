import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyMobileAll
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
namespace Weaken
open ProofTree.Move (form proofAt)

def law (k : Nat) (ρ : Program 2) (N p s log labels tape bound c : Term n) :=
  Formula.imp (Parametric.valid ρ N p s log (owner c) (form c) (proofAt c) c)
    (.imp (Tree.ok k labels tape bound s c) (Seal.Tree.ok labels tape bound s c))

def schema (k : Nat) (ρ : Program 2) : Formula 8 :=
  law k ρ (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def values (N p s log labels tape bound c : Term n) : Fin 8 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases labels (Fin.cases tape
    (Fin.cases bound (Fin.cases c Fin.elim0)))))))

theorem free (k : Nat) (ρ : Program 2) : QuantifierFree (schema k ρ) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))

set_option maxHeartbeats 1200000 in
theorem inst (k : Nat) (ρ : Program 2) (N p s log labels tape bound c : Term n) :
    (schema k ρ).subst (values N p s log labels tape bound c) = law k ρ N p s log labels tape bound c := by
  simp only [schema,law,Tree.ok,Tree.value,Seal.Tree.ok,Seal.Tree.value,Parametric.valid,ProofTree.child,ProofTree.stamp,
    Cert.header,Cert.pointer,Cert.details,TreeScan.node,Parametric.value,ProofTree.config,
    owner,form,proofAt,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def params (N p s log labels tape bound : Term n) :=
  pair (ProofTree.config N p s log) (pair labels (pair tape bound))

def fields : Arguments 2 8 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let t := L (.proj 1)
  let s := R (.proj 1)
  .cons (L t) (.cons (L (R t)) (.cons (L (R (R t))) (.cons (R (R (R t)))
    (.cons (L s) (.cons (L (R s)) (.cons (R (R s)) (.cons (.proj 0) .nil)))))))

def check (k : Nat) (ρ : Program 2) : Program 2 := .comp (Test.code (schema k ρ)) fields

def below (k : Nat) (ρ : Program 2) (N p s log labels tape bound i : Term n) :=
  Inputs.passes (check k ρ) i (params N p s log labels tape bound)

def checkEq (k : Nat) (ρ : Program 2) (N p s log labels tape bound c : Term n) :
    Proof Δ (.eq (.binary (check k ρ) c (params N p s log labels tape bound))
      (.app (Test.code (schema k ρ)) (values N p s log labels tape bound c))) := by
  let ts := Path.binaryArgs c (params N p s log labels tape bound)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log labels tape bound)) := .equation (.proj 1 ts)
  have l := Path.Copy.L e
  have r := Path.Copy.R e
  refine Proof.replaceArgs (f := Test.code (schema k ρ)) (xs := argumentTerms ts fields)
    (ys := values N p s log labels tape bound c) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L l) (consEq (Path.Copy.L (Path.Copy.R l)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R l))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R l)))
    (consEq (Path.Copy.L r) (consEq (Path.Copy.L (Path.Copy.R r)) (consEq (Path.Copy.R (Path.Copy.R r))
      (consEq a (fun j => Fin.elim0 j))))))))

def earlier (ih : Proof Δ (below k ρ N p s log labels tape bound i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c)))
    (old : Proof Δ (Parametric.valid ρ N p s log y f x c))
    (ok : Proof Δ (Tree.ok k labels tape bound s c)) : Proof Δ (Seal.Tree.ok labels tape bound s c) := by
  have hit := (Test.correct _ (free k ρ)).take
    ((checkEq k ρ N p s log labels tape bound c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at hit
  exact .impElim (.impElim hit (Parametric.canonical old)) ok

def advanceTree (ih : Proof Δ (below k ρ N p s log labels tape bound c))
    (old : Proof Δ (Parametric.valid ρ N p s log y f x c))
    (ok : Proof Δ (Tree.ok k labels tape bound s c)) : Proof Δ (Seal.Tree.ok labels tape bound s c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have ops := Proof.conjRight (Parametric.read old)
  have facts := Tree.read old ok
  have kids := Proof.conjRight facts
  refine (mapTwo (paramCourse Seal.Tree.step) shape (.refl (pair (pair labels tape) (pair bound s)))).eqTrans
    (Seal.Tree.make _ _ (.conjIntro (forget (.conjLeft facts)) (.conjIntro (.impIntro ?_)
      (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have tag : Proof (P :: Δ) P := assumeEq
    have sub := Proof.conjRight (Proof.impElim (.conjLeft (PRA.under P ops)) tag)
    have chk := Proof.impElim (.conjLeft (PRA.under P kids)) tag
    exact .conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft sub) (.conjLeft chk))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight sub) (.conjRight chk))
  · let P := Formula.eq (hd f) (.numeral 10)
    have tag : Proof (P :: Δ) P := assumeEq
    have sub := Proof.impElim (.conjLeft (.conjRight (PRA.under P ops))) tag
    have chk := Proof.impElim (.conjLeft (.conjRight (PRA.under P kids))) tag
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight sub)) chk
  · let P := Formula.eq (hd f) (.numeral 11)
    have tag : Proof (P :: Δ) P := assumeEq
    have sub := Proof.impElim (.conjRight (.conjRight (PRA.under P ops))) tag
    have chk := Proof.impElim (.conjRight (.conjRight (PRA.under P kids))) tag
    exact earlier (PRA.under P ih) (PRA.under P left) (.conjRight sub) chk

def advance (ih : Proof Δ (below k ρ N p s log labels tape bound i)) :
    Proof Δ (below k ρ N p s log labels tape bound (.unary .succ i)) := by
  let P := Parametric.valid ρ N p s log (owner i) (form i) (proofAt i) i
  let Q := Tree.ok k labels tape bound s i
  have src : Proof (P :: Δ) P := .logical (.premise .zero)
  have lawAt : Proof Δ (law k ρ N p s log labels tape bound i) :=
    .impIntro (.impIntro (advanceTree (PRA.under Q (PRA.under P ih)) (PRA.under Q src) assumeEq))
  rw [← inst] at lawAt
  exact (Inputs.yes ((checkEq _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k ρ)).give lawAt))).eqTrans ih

def all (k : Nat) (ρ : Program 2) (N p s log labels tape bound i : Term n) :
    Proof Δ (below k ρ N p s log labels tape bound i) := by
  let e := params N p s log labels tape bound
  let A := Inputs.passes (check k ρ) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (check k ρ) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise p) (rise s) (rise log) (rise labels) (rise tape) (rise bound) := by
        simp only [e,params,ProofTree.config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok


def extract (old : Proof Δ (Parametric.valid ρ N p s log y f x c))
    (ok : Proof Δ (Tree.ok k labels tape bound s c)) : Proof Δ (Seal.Tree.ok labels tape bound s c) :=
  earlier (all k ρ N p s log labels tape bound (.unary .succ c)) (withinSelf _) old ok

def extractLaw (k : Nat) (ρ : Program 2) (N p s log labels tape bound y f x c : Term n) :=
  Formula.imp (Parametric.valid ρ N p s log y f x c)
    (.imp (Tree.ok k labels tape bound s c) (Seal.Tree.ok labels tape bound s c))

def extractInPRA (k : Nat) (ρ : Program 2) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (extractLaw k ρ (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (extract (ρ := ρ) (k := k) (N := .var 10) (p := .var 9)
    (log := .var 7) (y := .var 3) (f := .var 2) (x := .var 1)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Weaken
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
