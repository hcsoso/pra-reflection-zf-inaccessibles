import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLegacyFiveRun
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

namespace Waiting
open SetCalls
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)

set_option linter.unusedSimpArgs false in
theorem modeSubst {m : Nat} (σ : Fin n → Term m) (d : Nat) (t : Term n) :
    (modeAt d t).subst σ = modeAt d (t.subst σ) := by
  simp only [modeAt,TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register.selected,Formula.subst,Service.mode,clauses,selectedKey,note,noteAt,Cert.pointer,
    Cert.details,Inputs.pick,Exit.neg,Annotation.left,Annotation.frame,Support.Check.which,
    Env.get,TreeScan.push,History.numberSubst,Exit.pos,Exit.branch,Term.subst_zero,
    Term.subst_one,tl,hd,pair,fst,snd,tagTerm,Term.subst_unary,Term.subst_binary,Term.subst_ternary]

def choose (d : Nat) (yes no : Program 2) :=
  Program.ifOne (Inputs.Test.code (modeAt d (.var 1))) yes no

def branch (d : Nat) (yes no : Program 2) {A : Formula n}
    (eq : Proof Δ (.eq u (.binary (choose d yes no) a t)))
    (hit : Proof (modeAt d t :: Δ) (modeAt d t) →
      Proof (modeAt d t :: Δ) (.eq u (.binary yes a t)) → Proof (modeAt d t :: Δ) A)
    (miss : Proof ((modeAt d t).neg :: Δ) (modeAt d t).neg →
      Proof ((modeAt d t).neg :: Δ) (.eq u (.binary no a t)) → Proof ((modeAt d t).neg :: Δ) A) :
    Proof Δ A := by
  let σ := Path.binaryArgs a t
  have free : QuantifierFree (modeAt d (.var (1 : Fin 2))) := .conj (.eq _ _) (.eq _ _)
  have chk := Inputs.Test.correct σ free
  rw [modeSubst] at chk
  refine TreeScan.Orient.split (modeAt d t) ?_ ?_
  · have tag : Proof (modeAt d t :: Δ) (modeAt d t) := .logical (.premise .zero)
    exact hit tag ((PRA.under _ eq).eqTrans (TreeScan.Orient.selectYes (u := yes) (v := no) (chk.give tag) (.refl _)))
  · have neg : Proof ((modeAt d t).neg :: Δ) (modeAt d t).neg := .logical (.premise .zero)
    have fail : Proof ((modeAt d t).neg :: Δ) (Formula.eq (.app (Inputs.Test.code (modeAt d (.var 1))) σ) .one).neg :=
      .impIntro (.impElim (PRA.under _ neg) (chk.take assumeEq))
    exact miss neg ((PRA.under _ eq).eqTrans (TreeScan.Orient.selectNo (u := yes) (v := no) fail (.refl _)))

def three (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  choose 3 (InsertionLeft.machineAt k init rest fallback)
    (choose 4 (InsertionRight.machineAt k init rest fallback) (CollectionStep.machineAt k init rest fallback))

def finish (old : Proof Δ (state k init rest fallback scanner a table t))
    (zero : Proof Δ (waitingAt t)) (skip : Proof Δ (Joint.remaining t))
    (eq : Proof Δ (.eq u (.binary (three k init rest fallback) a t))) :
    Proof Δ (advanced k init rest fallback scanner a table t u) := by
  have tag := Stretch.supported old zero skip
  have no := Proof.conjLeft skip
  refine branch 3 _ _ eq ?_ ?_
  · intro kind out
    exact InsertionLeft.step (PRA.under _ old) (.conjLeft kind) (PRA.under _ no) (.conjRight kind) out
  · intro notThree next
    have options := Proof.impElim (PRA.under _ tag) notThree
    have h := PRA.under (modeAt 3 t).neg old
    have rest₀ := PRA.under (modeAt 3 t).neg no
    refine branch 4 _ _ next ?_ ?_
    · intro kind out
      exact InsertionRight.step (PRA.under _ h) (.conjLeft kind) (PRA.under _ rest₀) (.conjRight kind) out
    · intro notFour out
      have kind := Proof.impElim (PRA.under _ options) notFour
      exact CollectionStep.step (PRA.under _ h) (.conjLeft kind) (PRA.under _ rest₀) (.conjRight kind) out

end Waiting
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
