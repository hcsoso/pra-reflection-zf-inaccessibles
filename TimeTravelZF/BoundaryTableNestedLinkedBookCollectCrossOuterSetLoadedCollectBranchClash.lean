import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchClock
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

def endsAt (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Waiting.loop k init rest fallback a (Branch.send u) j

theorem endsSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a j u : Term n) :
    (endsAt k init rest fallback a j u).subst σ =
      endsAt k init rest fallback (a.subst σ) (j.subst σ) (u.subst σ) := by
  simp only [endsAt,Waiting.loop,Branch.send,Branch.issue,Left.Register.pack,Decode.branch,tagged,TreeScan.argument,
    TreeScan.instr,TreeScan.fields,Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,Replay.data,
    hd,tl,pair,fst,snd,Term.subst_binary,Term.subst_unary,numberSubst]
  all_goals rfl


def runCode (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (Branch.restart k (.var 0) (endsAt k init rest fallback (.var 0) (.var 1) (.var 2)))

def runEq (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (runCode k init rest fallback) a j u)
      (Branch.restart k a (endsAt k init rest fallback a j u))) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (Branch.restart k (.var 0) (endsAt k init rest fallback (.var 0) (.var 1) (.var 2)))
  rw [Branch.restartSubst,endsSubst] at h
  exact h


def move (eq : Proof Δ (.eq t u)) (old : Proof Δ (register k init rest fallback scanner a table t)) :
    Proof Δ (register k init rest fallback scanner a table u) := by
  let A : Formula 3 := register k init rest fallback scanner (.var 0) (.var 1) (.var 2)
  have H (x : Term n) : A.subst (Generate.triple a table x) = register k init rest fallback scanner a table x := by
    unfold A
    rw [registerSubst]
    rfl
  rw [← H] at old ⊢
  exact Annotation.transport (A := A) (registerFree _ _ _ _ _ _ _ _)
    (consEq (.refl _) (consEq (.refl _) (consEq eq (fun i => Fin.elim0 i)))) old

def advanced (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t u : Term n) :=
  Formula.conj (register k init rest fallback scanner a table u)
    (Internal.lower (fst u) (.unary .succ (fst t)))

def clash (j₀ : Nat) (j : Term n)
    (old : Proof Δ (register (j₀+1) init rest fallback scanner a table u))
    (no : Proof Δ (Stretch.legal (j₀+1) init rest fallback a j).neg)
    (hit : Proof Δ (enabledAt (clashGate scanner) u)) :
    Proof Δ (advanced (j₀+1) init rest fallback scanner a table u (.ternary (runCode (j₀+1) init rest fallback) a j u)) := by
  let k := j₀+1
  have first := beginCall old ((recognize scanner u).take hit)
  have result := Waiting.segment j₀ j first
  have eq := runEq (Δ := Δ) k init rest fallback a j u
  have time := Proof.conjRight (Proof.impElim (Waiting.clockBound j₀ init rest fallback scanner a table (Branch.send u) j) first)
  have dest := (mapOne .leftCode eq).eqTrans (pairFields.left _ _)
  have start := Left.Register.stamp (Δ := Δ) (fst u) (fst (Replay.books (snd (snd u))))
    (fst (snd (snd u))) (fst (snd u)) (fst (Replay.data (snd (snd u)))) (snd (Replay.books (snd (snd u))))
    (fst (Replay.inputs (snd (snd u)))) (snd (Replay.inputs (snd (snd u)))) (fst (Replay.evidence (snd (snd u))))
    (Replay.Clash.subject (snd (snd u)))
    (Decode.branch (fst (Replay.headPair (snd (snd u)))) (snd (Replay.headPair (snd (snd u))))
      (fst (Replay.data (snd (snd u)))) (fst (Replay.inputs (snd (snd u)))) (snd (Replay.inputs (snd (snd u))))
      (fst (Replay.evidence (snd (snd u)))) (fst (Replay.books (snd (snd u)))) (snd (Replay.books (snd (snd u)))))
  exact .conjIntro (move eq.symmEq (restart (.impElim (.conjRight result) no)))
    (replaceBound dest.symmEq (mapOne .succ start) (incBound time))

def clashInPRA (j₀ : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    let k := j₀+1
    Proof (n := 0) [] (.all (.all (.all (.all (.imp
      (register k init rest fallback scanner (.var 3) (.var 2) (.var 0))
      (.imp (Stretch.legal k init rest fallback (.var 3) (.var 1)).neg
      (.imp (enabledAt (clashGate scanner) (.var 0))
        (advanced k init rest fallback scanner (.var 3) (.var 2) (.var 0)
          (.ternary (runCode k init rest fallback) (.var 3) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (clash j₀ (.var 1) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end Reentry
end Shared
end Collect
end Permit
end Loaded
end SetBirth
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
