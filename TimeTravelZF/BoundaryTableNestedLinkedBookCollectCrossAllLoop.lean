import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossAllStep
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
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace ServiceLoop
open Left.Register (clock papers localData clauses)
open Answer.Queue (decision supported)
theorem waitingAtFree (t : Term n) : QuantifierFree (waitingAt t) := by
  repeat' first | apply QuantifierFree.imp | apply QuantifierFree.conj | apply QuantifierFree.eq | apply QuantifierFree.falsum

set_option linter.unusedSimpArgs false in
theorem waitingAtSubst {m : Nat} (σ : Fin n → Term m) (t : Term n) :
    (waitingAt t).subst σ = waitingAt (t.subst σ) := by
  simp only [waitingAt,Left.Register.modeAt,Formula.neg,Formula.subst,Service.mode,
    Left.Register.selected,Left.Register.clauses,selectedKey,note,noteAt,Cert.pointer,
    Cert.details,Inputs.pick,Exit.neg,Annotation.left,Annotation.frame,Support.Check.which,
    Env.get,TreeScan.push,History.numberSubst,Exit.pos,Exit.branch,Term.subst_zero,
    Term.subst_one,tl,hd,pair,fst,snd,tagTerm,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Term.numeral]
  all_goals rfl

def gate : Program 3 := Inputs.Test.code (waitingAt (.var 1))

def reflects (j t b : Term n) :
    Inputs.Test.Reflects (Generate.triple j t b) gate (waitingAt t) := by
  have h := Inputs.Test.correct (Generate.triple j t b) (waitingAtFree (.var 1))
  rw [waitingAtSubst] at h
  exact h

def tick (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Program.ifOne gate ((updateCall k init rest fallback).apply₂
    (Program.leftCode.apply₁ (.proj 2)) (.proj 1)) (.proj 1)

def loop (k : Nat) (init : Program 1) (rest fallback : Program 3) (a t j : Term n) :=
  Term.binary (.recNat .rightCode (tick k init rest fallback)) j (pair a t)

def start (k : Nat) (init : Program 1) (rest fallback : Program 3) (a t : Term n) :
    Proof Δ (.eq (loop k init rest fallback a t .zero) t) :=
  (recBase (pair a t) .rightCode (tick k init rest fallback)).eqTrans (pairFields.right a t)

def advanceEq (ok : Proof Δ (waitingAt (loop k init rest fallback a t j))) :
    Proof Δ (.eq (loop k init rest fallback a t (.unary .succ j))
      (.binary (updateCall k init rest fallback) a (loop k init rest fallback a t j))) := by
  let v := loop k init rest fallback a t j
  let σ := Generate.triple j v (pair a t)
  have input := (unaryComp .leftCode (.proj 2) σ
    (show Proof Δ (.eq (.app (.proj 2) σ) (pair a t)) from .equation (.proj 2 σ))).eqTrans
      (pairFields.left a t)
  exact (recStep j (pair a t) .rightCode (tick k init rest fallback)).eqTrans
    (TreeScan.Orient.selectYes ((reflects j v (pair a t)).give ok)
      (binaryComp (updateCall k init rest fallback) _ (.proj 1) σ input (.equation (.proj 1 σ))))

def holdEq (no : Proof Δ (waitingAt (loop k init rest fallback a t j)).neg) :
    Proof Δ (.eq (loop k init rest fallback a t (.unary .succ j))
      (loop k init rest fallback a t j)) := by
  let v := loop k init rest fallback a t j
  let σ := Generate.triple j v (pair a t)
  have neg : Proof Δ (Formula.eq (.app gate σ) .one).neg :=
    .impIntro (.impElim (PRA.under _ no) ((reflects j v (pair a t)).take assumeEq))
  exact (recStep j (pair a t) .rightCode (tick k init rest fallback)).eqTrans
    (TreeScan.Orient.selectNo neg (.equation (.proj 1 σ)))

def changeWaitingAt (e : Proof Δ (.eq t u)) (ok : Proof Δ (waitingAt t)) :
    Proof Δ (waitingAt u) := by
  let A : Formula 1 := waitingAt (.var 0)
  let env := fun x : Term n => fun _ : Fin 1 => x
  have H (x : Term n) : A.subst (env x) = waitingAt x := by
    unfold A
    rw [waitingAtSubst]
    rfl
  rw [← H] at ok ⊢
  exact Annotation.transport (A := A) (waitingAtFree _) (fun _ => e) ok


end ServiceLoop
end Vault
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
