import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOrdinaryClock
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
namespace Branch
open Left.Register (papers localData clauses)

open Answer.Queue (decision)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState

def atBranch (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table u : Term n) :=
  ready k init (Driver.dispatch k) (Driver.tailAt k rest) (Driver.response k)
    (decision k fallback) scanner a (fst u) table (fst (snd u)) (snd (snd u))

def pack (i tape t : Term n) := pair i (pair tape t)

def send (u : Term n) := issue (fst u) (fst (snd u)) (snd (snd u))
def endsAt (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Answer.Queue.loop k init rest fallback a (send u) j

def restart (k : Nat) (a t : Term n) :=
  let q := Control.callState (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (fst (papers t)) (snd (snd (localData t)))
  let v := pair (snd (papers t)) (.ternary (Control.execute true k) .zero (pair .zero q) (SourceBudget.input k a))
  pack (.unary .succ (Left.Register.clock t)) (fst (localData t)) v

def change {tape₁ : Term n}
    (ei : Proof Δ (.eq i j)) (et : Proof Δ (.eq tape tape₁)) (e : Proof Δ (.eq t u))
    (old : Proof Δ (state k init rest decide scanner a i table tape t)) :
    Proof Δ (state k init rest decide scanner a j table tape₁ u) := by
  let A := state k init rest decide scanner (.var 3) (.var 0) (.var 4) (.var 1) (.var 2) (n := 5)
  let σ : Term n → Term n → Term n → Fin 5 → Term n := fun l x y : Term n => Fin.cases l (Fin.cases x (Fin.cases y (Fin.cases a (Fin.cases table Fin.elim0))))
  have inst (l x y : Term n) : A.subst (σ l x y) = state k init rest decide scanner a l table x y := by
    unfold A
    rw [stateSubst]
    rfl
  rw [← inst] at old ⊢
  exact Annotation.transport (A := A) (σ := σ i tape t) (τ := σ j tape₁ u)
    (stateFree _ _ _ _ _ _ _ _ _ _) (consEq ei (consEq et (consEq e (fun _ => .refl _)))) old

def unpackReturn (ok : Proof Δ (Vault.strong k init rest fallback scanner a table t))
    (nz : Proof Δ (returning t)) :
    Proof Δ (atBranch k init rest fallback scanner a table (restart k a t)) := by
  have h := returnToBranch ok nz
  have e := Control.executeEq (Δ := Δ) true k .zero .zero (SourceBudget.input k a)
    (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
    (fst (papers t)) (snd (snd (localData t)))
  have top := Proof.refl (Δ := Δ) (restart k a t)
  have data := rightField top
  exact change (leftField top).symmEq (leftField data).symmEq
    ((mapTwo .pairCode (.refl _) e.symmEq).eqTrans (rightField data).symmEq) h

theorem endsSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a j u : Term n) :
    (endsAt k init rest fallback a j u).subst σ =
      endsAt k init rest fallback (a.subst σ) (j.subst σ) (u.subst σ) := by
  simp only [endsAt,Answer.Queue.loop,send,issue,Left.Register.pack,Decode.branch,tagged,TreeScan.argument,
    TreeScan.instr,TreeScan.fields,Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,Replay.data,
    hd,tl,pair,fst,snd,Term.subst_binary,Term.subst_unary,numberSubst]
  all_goals rfl

theorem restartSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (a t : Term n) :
    (restart k a t).subst σ = restart k (a.subst σ) (t.subst σ) := by
  simp only [restart,pack,Left.Register.clock,papers,localData,clauses,Control.callState,commandState,
    pair,fst,snd,inputSubst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst]

end Branch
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
