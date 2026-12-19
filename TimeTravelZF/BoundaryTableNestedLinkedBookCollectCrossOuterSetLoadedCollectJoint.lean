import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectMinimumRun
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

namespace Joint

def regular (t : Term n) :=
  Formula.conj (waitingAt t) (.eq (Service.mode (note (keyAt t))) .one)

def minimum (t : Term n) :=
  Formula.conj (waitingAt t) (.eq (Service.mode (note (keyAt t))) (.numeral 2))


theorem minimumFree (t : Term n) : QuantifierFree (minimum t) := .conj (.eq _ _) (.eq _ _)


set_option linter.unusedSimpArgs false in
theorem minimumSubst {m : Nat} (σ : Fin n → Term m) (t : Term n) :
    (minimum t).subst σ = minimum (t.subst σ) := by
  simp only [minimum,waitingAt,keyAt,Formula.subst,Service.mode,clauses,selectedKey,note,noteAt,Cert.pointer,
    Cert.details,Inputs.pick,Exit.neg,Annotation.left,Annotation.frame,Support.Check.which,
    Env.get,TreeScan.push,History.numberSubst,Exit.pos,Exit.branch,Term.subst_zero,
    Term.subst_one,tl,hd,pair,fst,snd,tagTerm,Term.subst_unary,Term.subst_binary,Term.subst_ternary]

def remaining (t : Term n) := Formula.conj (skipped t) (.conj (regular t).neg (minimum t).neg)

theorem regularFree (t : Term n) : QuantifierFree (regular t) := .conj (.eq _ _) (.eq _ _)


set_option linter.unusedSimpArgs false in
theorem regularSubst {m : Nat} (σ : Fin n → Term m) (t : Term n) :
    (regular t).subst σ = regular (t.subst σ) := by
  simp only [regular,waitingAt,keyAt,Formula.subst,Service.mode,clauses,selectedKey,note,noteAt,Cert.pointer,
    Cert.details,Inputs.pick,Exit.neg,Annotation.left,Annotation.frame,Support.Check.which,
    Env.get,TreeScan.push,History.numberSubst,Exit.pos,Exit.branch,Term.subst_zero,
    Term.subst_one,tl,hd,pair,fst,snd,tagTerm,Term.subst_unary,Term.subst_binary,Term.subst_ternary]

def afterRegular (k : Nat) (nextStep : Program 2) :=
  Program.ifOne (Inputs.Test.code (minimum (.var 1))) (Vault.Lower.program k Ledger.Minimum.Gate.catalog) nextStep

def handleMinimum (nextStep : Program 2)
    (current : Proof Δ (state k init rest fallback scanner a table t))
    (skipped₀ : Proof Δ (skipped t)) (hit : Proof Δ (remaining t).neg)
    (no : Proof Δ (regular t).neg)
    (eq : Proof Δ (.eq u (.binary (afterRegular k nextStep) a t))) :
    Proof Δ (advanced k init rest fallback scanner a table t u) := by
  let M := Vault.Lower.program k Ledger.Minimum.Gate.catalog
  have chk := Inputs.Test.correct (Path.binaryArgs a t) (minimumFree (.var 1))
  rw [minimumSubst] at chk
  refine TreeScan.Orient.split (minimum t) ?_ ?_
  · have tag : Proof (minimum t :: Δ) (minimum t) := .logical (.premise .zero)
    exact MinimumStep.step (PRA.under _ current) (.conjLeft tag) (PRA.under _ skipped₀) (.conjRight tag)
      ((PRA.under _ eq).eqTrans (TreeScan.Orient.selectYes (u := M) (v := nextStep)
        (chk.give tag) (.refl _)))
  · exact .absurd (.impElim (PRA.under _ hit) (.conjIntro (PRA.under _ skipped₀)
      (.conjIntro (PRA.under _ no) (.logical (.premise .zero)))))

def otherwise (k : Nat) (init : Program 1) (rest fallback : Program 3) (nextStep : Program 2) :=
  Program.ifOne (Inputs.Test.code (regular (.var 1))) (Pin.machineAt k init rest fallback) (afterRegular k nextStep)

def update (k : Nat) (init : Program 1) (rest fallback : Program 3) (nextStep : Program 2) :=
  dispatch k init rest fallback (otherwise k init rest fallback nextStep)

def forward (j₀ : Nat) (nextStep : Program 2)
    (old : Proof Δ (state (j₀+1) init rest fallback scanner a table t))
    (yes : Proof Δ (remaining t).neg)
    (choice : Proof Δ (.eq u (.binary (update (j₀+1) init rest fallback nextStep) a t))) :
    Proof Δ (advanced (j₀+1) init rest fallback scanner a table t u) := by
  let k := j₀+1
  let σ := Path.binaryArgs a t
  let R := Pin.machineAt k init rest fallback
  have chk := Inputs.Test.correct σ (regularFree (.var 1))
  rw [regularSubst] at chk
  refine dispatchStep j₀ (otherwise k init rest fallback nextStep) old choice ?_
  intro Γ current skipped₀ eq
  have hit := PRA.under (active .counter t).neg (PRA.under (active .graph t).neg
    (PRA.under (active .collection t).neg (PRA.under (active .roof t).neg yes)))
  refine TreeScan.Orient.split (regular t) ?_ ?_
  · have tag := show Proof (regular t :: (active .counter t).neg :: (active .graph t).neg ::
        (active .collection t).neg :: (active .roof t).neg :: Δ) (regular t) from .logical (.premise .zero)
    exact Pin.step (PRA.under _ current) (.conjLeft tag) (PRA.under _ skipped₀) (.conjRight tag)
      ((PRA.under _ eq).eqTrans (TreeScan.Orient.selectYes (u := R) (v := afterRegular k nextStep)
        (chk.give tag) (.refl _)))
  · have no : Proof ((regular t).neg :: Γ) (regular t).neg := .logical (.premise .zero)
    have fail : Proof ((regular t).neg :: Γ) (Formula.eq (.app (Inputs.Test.code (regular (.var 1))) σ) .one).neg :=
      .impIntro (.impElim (PRA.under _ no) (chk.take assumeEq))
    exact handleMinimum nextStep (PRA.under _ current) (PRA.under _ skipped₀) (PRA.under _ hit) no
      ((PRA.under _ eq).eqTrans (TreeScan.Orient.selectNo (u := R) (v := afterRegular k nextStep)
        fail (.refl _)))

def forwardInPRA (j₀ : Nat) (init : Program 1) (rest fallback scanner : Program 3) (nextStep : Program 2) :
    Proof (n := 0) [] (.all (.all (.all (.imp
      (.conj (state (j₀+1) init rest fallback scanner (.var 2) (.var 1) (.var 0)) (remaining (.var 0)).neg)
      (advanced (j₀+1) init rest fallback scanner (.var 2) (.var 1) (.var 0)
        (.binary (update (j₀+1) init rest fallback nextStep) (.var 2) (.var 0))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  exact forward j₀ nextStep (.conjLeft (.logical (.premise .zero)))
    (.conjRight (.logical (.premise .zero))) (.refl _)

end Joint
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
