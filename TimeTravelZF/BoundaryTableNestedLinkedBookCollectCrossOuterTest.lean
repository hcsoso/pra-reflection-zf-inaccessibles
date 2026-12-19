import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossAllRoute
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
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
def clashAt (scanner : Program 3) (t : Term n) := Branch.enabled scanner (snd (snd t))

theorem clashSubst {m : Nat} (σ : Fin n → Term m) (scanner : Program 3) (t : Term n) :
    (clashAt scanner t).subst σ = clashAt scanner (t.subst σ) := by
  simp only [clashAt,Branch.enabled,TreeScan.enabled,TreeScan.ctx,TreeScan.branchValue,lhs,rhs,
    Replay.headPair,Replay.inputs,Replay.data,TreeScan.fields,hd,tl,fst,snd,Formula.subst,Term.subst_ternary,
    Term.subst_unary,Term.subst_one]

def clashGate (scanner : Program 3) : Program 1 := Inputs.Test.code (clashAt scanner (.var 0))

def enabledAt (gate₀ : Program 1) (t : Term n) := Formula.eq (.unary gate₀ t) .one

def recognize (scanner : Program 3) (t : Term n) :
    Inputs.Test.Reflects (Fin.cases t Fin.elim0) (clashGate scanner) (clashAt scanner t) := by
  have free : QuantifierFree (clashAt scanner (.var 0) (n := 1)) := .conj (.eq _ _) (.eq _ _)
  have test := Inputs.Test.correct (Fin.cases t Fin.elim0) free
  rw [clashSubst] at test
  exact test

def shift (eq : Proof Δ (.eq t u))
    (old : Proof Δ (atBranch k init rest fallback scanner a table t)) :
    Proof Δ (atBranch k init rest fallback scanner a table u) :=
  Branch.change (mapOne .leftCode eq) (mapOne .leftCode (mapOne .rightCode eq))
    (mapOne .rightCode (mapOne .rightCode eq)) old

theorem branchFree (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t : Term n) :
    QuantifierFree (atBranch k init rest fallback scanner a table t) :=
  Branch.stateFree _ _ _ _ _ _ _ _ _ _

theorem branchSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) (a table t : Term n) :
    (atBranch k init rest fallback scanner a table t).subst σ =
      atBranch k init rest fallback scanner (a.subst σ) (table.subst σ) (t.subst σ) := by
  simp only [atBranch,Branch.ready,Branch.stateSubst,fst,snd,Term.subst_unary]

def missed (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j : Term n) :=
  (Answer.Queue.legal k init rest fallback a j).neg

theorem missedSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a j : Term n) :
    (missed k init rest fallback a j).subst σ =
      missed k init rest fallback (a.subst σ) (j.subst σ) := by
  simp only [missed,Answer.Queue.legal,Inputs.passes,Inputs.bad,Formula.neg,Formula.subst,
    inputSubst,Term.subst_binary,Term.subst_zero]

def advanced (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t u : Term n) :=
  Formula.conj (atBranch k init rest fallback scanner a table u)
    (Internal.lower (fst u) (.unary .succ (fst t)))

def Steps (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (gate₀ : Program 1) (step₀ : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {a table j t : Term m},
    Proof Γ (atBranch k init rest fallback scanner a table t) →
    Proof Γ (missed k init rest fallback a j) →
    Proof Γ (enabledAt gate₀ t) →
    Proof Γ (advanced k init rest fallback scanner a table t (.ternary step₀ a j t))

def clashSteps (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Steps k init rest fallback scanner (clashGate scanner) (ServiceLoop.runCode k init rest fallback) := by
  intro m Γ a table j t old no hit
  have data := Proof.conjRight (ServiceLoop.dispatch j old ((recognize scanner t).take hit))
  exact .conjIntro (.impElim (.conjRight data) no) (.conjLeft data)
end Outer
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
