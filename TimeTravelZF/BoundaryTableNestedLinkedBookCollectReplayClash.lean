import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplayResume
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
variable {next : Term n}

variable {fallback : Program 3}

def change (hi : Proof Δ (.eq i j)) (ht : Proof Δ (.eq t u))
    (ok : Proof Δ (state k init rest decide scanner a i table t)) :
    Proof Δ (state k init rest decide scanner a j table u) := by
  let A := state k init rest decide scanner (.var 2) (.var 0) (.var 3) (.var 1) (n := 4)
  let σ : Term n → Term n → Fin 4 → Term n :=
    fun l r => Fin.cases l (Fin.cases r (Fin.cases a (Fin.cases table Fin.elim0)))
  have inst (l r : Term n) : A.subst (σ l r) = state k init rest decide scanner a l table r := by
    unfold A
    rw [stateSubst]
    rfl
  rw [← inst] at ok ⊢
  exact Annotation.transport (A := A) (σ := σ i t) (τ := σ j u) (stateFree _ _ _ _ _ _ _ _ _)
    (Annotation.consEq hi (Annotation.consEq ht (fun _ => .refl _))) ok

def passes (ok : Proof Δ (state k init rest decide scanner a i table t)) :
    Proof Δ (Book.passedAt k init rest decide a i) :=
  .conjLeft (.conjLeft (.conjLeft ok))

namespace Clash
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState

def subject (t : Term n) := TreeScan.argument (snd (headPair t))

def applies (scanner : Program 3) (t : Term n) :=
  let z := selectedKey (fst (inputs t)) (fst (evidence t)) (subject t)
  Formula.conj (TreeScan.enabled clashRule scanner (snd (headPair t)) (fst (inputs t)))
    (nonzeroTerm (Annotation.left (note z)))

def updateAt (k : Nat) (a t : Term n) :=
  let q := Control.callState (fst (inputs t)) (fst (evidence t)) (subject t)
    (fst (books t)) (snd (books t))
  pair (fst t) (.ternary (Control.execute true k) .zero (pair .zero q) (SourceBudget.input k a))

theorem updateSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (a t : Term n) :
    (updateAt k a t).subst σ = updateAt k (a.subst σ) (t.subst σ) := by
  simp only [updateAt,Control.callState,commandState,subject,TreeScan.argument,TreeScan.instr,
    TreeScan.fields,headPair,books,inputs,evidence,data,hd,tl,pair,fst,snd,inputSubst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst]

theorem appliesSubst {m : Nat} (σ : Fin n → Term m) (scanner : Program 3) (t : Term n) :
    (applies scanner t).subst σ = applies scanner (t.subst σ) := by
  simp only [applies,nonzeroTerm,Formula.neg,Annotation.left,note,noteAt,selectedKey,Cert.pointer,
    Cert.details,Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,subject,TreeScan.argument,
    TreeScan.instr,TreeScan.fields,TreeScan.enabled,TreeScan.ctx,TreeScan.branchValue,lhs,rhs,
    headPair,inputs,evidence,data,hd,tl,fst,snd,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst]

def advance
    (old : Proof Δ (state k init (Service.emitAt k rest) (Service.update k fallback) scanner a i table t))
    (ok : Proof Δ (applies scanner t)) :
    Proof Δ (state k init (Service.emitAt k rest) (Service.update k fallback) scanner a
      (.unary .succ i) table (updateAt k a t)) := by
  have both := recover old
  have pre := Proof.conjLeft both
  have en := Proof.conjLeft ok
  have nz := Proof.conjRight ok
  have landed := Returning.advance (rest := switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
    (fallback := switchAt 9 (Dispatch.nextTag 8) fallback) pre en nz
  have deep := ArithmeticReturn.ordinary (rest := switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
    pre en nz (.conjRight both)
  have eq := Control.executeEq (Δ := Δ) true k .zero .zero (SourceBudget.input k a)
    (fst (inputs t)) (fst (evidence t)) (subject t) (fst (books t)) (snd (books t))
  exact store (mapTwo .pairCode (.refl _) eq) (enter landed deep)

end Clash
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
