import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterInstance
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
namespace Invoke
inductive Kind where
  | split
  | inst

def rule : Kind → Program 3
  | .split => splitRule
  | .inst => Inst.rule

def beginAt (mode : Kind) (u : Term n) :=
  let t := snd (snd u)
  let make := match mode with
    | .split => @splitStart n
    | .inst => @instStart n
  make (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

def start (mode : Kind) (old : Proof Δ (atBranch k init rest fallback Replace.scanner a table u))
    (hit : Proof Δ (ruleAt (rule mode) Replace.scanner u)) :
    Proof Δ (strong k init rest fallback Replace.scanner a table (beginAt mode u)) := by
  cases mode with
  | split => exact split (.conjLeft old) (.conjRight old) hit
  | inst => exact inst (.conjLeft old) (.conjRight old) hit

def stamp (mode : Kind) (u : Term n) :
    Proof Δ (.eq (Left.Register.clock (beginAt mode u)) (fst u)) := by
  cases mode <;> exact leftField (leftField (Proof.refl _))

theorem beginSubst {m : Nat} (σ : Fin n → Term m) (mode : Kind) (u : Term n) :
    (beginAt mode u).subst σ = beginAt mode (u.subst σ) := by
  cases mode <;> simp only [beginAt,splitStart,instStart,Left.Register.pack,
    Thin.Instance.context,Thin.Instance.value,Thin.Instance.trees,Thin.Instance.cert,
    Join.context,Join.values,Join.trees,Join.cert,Join.value,Join.aligned,Exit.premise,
    targetJoin,joinCode,evidencePair,Inputs.pick,Exit.pos,Env.get,ProofTree.Context.owner,Cert.details,
    Path.Retain.restoreTree,Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,
    Path.limit,Travel.plus,Env.extended,TreeScan.node,Cert.header,TreeScan.push,tagTerm,
    Decode.branch,tagged,TreeScan.argument,TreeScan.instr,TreeScan.fields,Replay.headPair,
    Replay.books,Replay.inputs,Replay.evidence,Replay.data,lhs,hd,tl,pair,fst,snd,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst]

def result (mode : Kind) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (ServiceLoop.loop k init rest fallback a (beginAt mode u) j)

def program (mode : Kind) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result mode k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (mode : Kind) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program mode k init rest fallback) a j u)
      (result mode k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result mode k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [Branch.restartSubst,ServiceLoop.loop,pair,Term.subst_binary,beginSubst] at h
  exact h

def execute (mode : Kind)
    (old : Proof Δ (atBranch k init rest fallback Replace.scanner a table u))
    (no : Proof Δ (missed k init rest fallback a j))
    (hit : Proof Δ (ruleAt (rule mode) Replace.scanner u)) :
    Proof Δ (advanced k init rest fallback Replace.scanner a table u
      (.ternary (program mode k init rest fallback) a j u)) :=
  transport (equation mode k init rest fallback a j u) (finish (start mode old hit) (stamp mode u) no)

def handler (mode : Kind) : Handler k init rest fallback Replace.scanner where
  gate := ruleGate (rule mode) Replace.scanner
  program := program mode k init rest fallback
  correct := by
    intro m Γ a table j t old no hit
    exact execute mode old no ((detect _ _ _).take hit)

def law (mode : Kind) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a table j u : Term n) :=
  Formula.imp (atBranch k init rest fallback Replace.scanner a table u)
    (.imp (missed k init rest fallback a j)
      (.imp (ruleAt (rule mode) Replace.scanner u)
        (advanced k init rest fallback Replace.scanner a table u
          (.ternary (program mode k init rest fallback) a j u))))

def executeInPRA (mode : Kind) (k : Nat) (init : Program 1) (rest fallback : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law mode k init rest fallback (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (execute mode (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
end Invoke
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
