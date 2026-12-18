import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastMarch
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

namespace Service
namespace Least
namespace Initial
namespace Journal
open Ledger.Minimum (savedFrame question liftedGoal contextAt parameters rest receiver trial literal)
open Ledger.Minimum.Build (args)
open Reindex
open Track.Batch (noteAt refAt images)
open Shelf (levelAt amountAt historyA historyB)

def pack (log shelf xs cs : Term n) := pair (Iterate.pack log xs cs) shelf
def bookAt (t : Term n) := fst (fst t)
def tokens (t : Term n) := Iterate.values (fst t)
def proofsAt (t : Term n) := Iterate.trees (fst t)

def update (k : Nat) (A : Aux.F) (i t N p b w : Term n) :=
  pair (Iterate.update k A i (fst t) N p b w) (Travel.snoc (snd t) (proofsAt t))

def body (k : Nat) (A : Aux.F) : Term 7 :=
  update k A (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)

def program (k : Nat) (A : Aux.F) : Program 6 := .recNat (.proj 0) (Test.term (body k A))

def run (k : Nat) (A : Aux.F) (i a N p b w : Term n) :=
  Term.app (program k A) (Fin.cases i (Ledger.Minimum.Build.args a N p b w))

def zero (k : Nat) (A : Aux.F) (a N p b w : Term n) :
    Proof Δ (.eq (run k A .zero a N p b w) a) :=
  (Proof.equation (.recZero (.proj 0) (Test.term (body k A)) (Ledger.Minimum.Build.args a N p b w))).eqTrans
    (.equation (.proj 0 _))

set_option maxHeartbeats 1800000 in
theorem bodySubst (k : Nat) (A : Aux.F) (σ : Fin 7 → Term n) :
    (body k A).subst σ = update k A (σ 0) (σ 1) (σ 3) (σ 4) (σ 5) (σ 6) := by
  simp only [body,update,proofsAt,Iterate.update,Iterate.pack,Iterate.values,Iterate.trees,
    nextLog,nextValue,nextTrees,newLog,token,cert,memo,
    markAt,pivotAt,clockAt,Series.Dynamic.point,Batch.Roofs.tick,Series.Dynamic.boardAt,
    Series.Dynamic.pagesAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,
    OrdinaryCall.append,reference,Links.ref,Links.target,Links.record,Links.number,Links.sourceF,
    Links.fixedPart,Links.site,Annotation.origin,Annotation.pivot,Annotation.counter,Annotation.left,
    Annotation.frame,Archive.Ledger.entry,Annotation.page,Links.context,Annotation.deps,Links.notes,
    Links.children,Annotation.encode,Birth.roof,Prefix.Check.body,Prefix.Check.entries,parts,controls,width,
    Travel.denial,Env.frozen,dest,Exit.branch,savedFrame,Env.packed,Env.obj,Env.nums,Ledger.Minimum.frame,
    Env.extended,Ledger.Minimum.contextAt,Ledger.Minimum.receiver,Ledger.Minimum.parameters,Ledger.Minimum.rest,question,trial,literal,enlarged,retag,rebuilt,
    Regular.Refill.repack,Nested.record,packet,note,noteAt,refAt,images,Shelf.saved,levelAt,Shelf.first,
    Shelf.second,amountAt,historyA,historyB,Cert.header,TreeScan.node,Cert.pointer,Cert.details,
    Grid.indices,Travel.mapped,Travel.snoc,Exit.neg,TreeScan.push,joinCode,tagTerm,val,size,
    hd,tl,fst,snd,pair,Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,Term.subst]

def step (k : Nat) (A : Aux.F) (i a N p b w : Term n) :
    Proof Δ (.eq (run k A (.unary .succ i) a N p b w)
      (update k A i (run k A i a N p b w) N p b w)) := by
  let σ : Fin 7 → Term n := Fin.cases i (Fin.cases (run k A i a N p b w) (Ledger.Minimum.Build.args a N p b w))
  have eq := Test.termEq (Δ := Δ) σ (body k A)
  rw [bodySubst] at eq
  exact (Proof.equation (.recSucc (.proj 0) (Test.term (body k A)) (Ledger.Minimum.Build.args a N p b w) i)).eqTrans eq

theorem substRun {m : Nat} (k : Nat) (A : Aux.F) (i a N p b w : Term n) (σ : Fin n → Term m) :
    (run k A i a N p b w).subst σ =
      run k A (i.subst σ) (a.subst σ) (N.subst σ) (p.subst σ) (b.subst σ) (w.subst σ) := by
  unfold run
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (fun i => Fin.elim0 i)))))) j <;> rfl

end Journal
end Initial
end Least
end Service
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
