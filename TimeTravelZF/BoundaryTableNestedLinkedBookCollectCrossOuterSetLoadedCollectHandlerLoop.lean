import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectHandlerStep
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

namespace DispatchAll
variable {gate₀ : Program 1} {step₀ : Program 3}
def claim (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (gate₀ : Program 1) (step₀ : Program 3) (a table j t i : Term n) :=
  Formula.imp (register k init rest fallback scanner a table t)
    (.imp (missed k init rest fallback a j)
      (invariant k init rest fallback scanner gate₀ a table t (loop gate₀ step₀ a j t i) i))

theorem claimSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) (gate₀ : Program 1) (step₀ : Program 3) (a table j t i : Term n) :
    (claim k init rest fallback scanner gate₀ step₀ a table j t i).subst σ =
      claim k init rest fallback scanner gate₀ step₀ (a.subst σ) (table.subst σ) (j.subst σ)
        (t.subst σ) (i.subst σ) := by
  simp only [claim,invariant,registerSubst,missedSubst,loop,enabledAt,fst,pair,Internal.lower,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]

theorem free (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (gate₀ : Program 1) (step₀ : Program 3) (a table j t i : Term n) :
    QuantifierFree (claim k init rest fallback scanner gate₀ step₀ a table j t i) :=
  .imp (registerFree _ _ _ _ _ _ _ _) (.imp (.imp (.eq _ _) .falsum)
    (.conj (registerFree _ _ _ _ _ _ _ _) (.conj (.eq _ _) (.imp (.eq _ _) (.eq _ _)))))

def iterate (steps : Steps k init rest fallback scanner gate₀ step₀) (a table j t i : Term n) :
    Proof Δ (claim k init rest fallback scanner gate₀ step₀ a table j t i) := by
  let A := claim k init rest fallback scanner gate₀ step₀ (rise a) (rise table) (rise j) (rise t) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (free _ _ _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      have eq := Outer.start (Δ := Δ) gate₀ step₀ a j t
      exact .impIntro (.impIntro (.conjIntro (Reentry.move (PRA.under _ (PRA.under _ eq.symmEq))
        (.logical (.premise (.succ .zero)))) (.conjIntro
          (replaceBound (PRA.under _ (PRA.under _ (mapOne .leftCode eq).symmEq)) (.refl _) (withinSelf _))
          (.impIntro (fitOfGap (zeroAdd _))))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.impIntro (progress steps (.logical (.premise .zero))
        (.impElim (.impElim (.logical (.premise (.succ (.succ .zero))))
          (.logical (.premise (.succ .zero)))) (.logical (.premise .zero))))))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def result (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (gate₀ : Program 1) (step₀ : Program 3) (a table j t : Term n) :=
  let u := loop gate₀ step₀ a j t j
  Formula.conj (register k init rest fallback scanner a table u)
    (.conj (Internal.lower (fst u) (fst t)) (enabledAt gate₀ u).neg)

def reduce (steps : Steps k init rest fallback scanner gate₀ step₀)
    (old : Proof Δ (register k init rest fallback scanner a table t))
    (no : Proof Δ (missed k init rest fallback a j)) :
    Proof Δ (result k init rest fallback scanner gate₀ step₀ a table j t) := by
  let u := loop gate₀ step₀ a j t j
  let P := enabledAt gate₀ u
  let q := Batch.Mixed.check k (policyAt k init rest fallback)
  let x := SourceBudget.input k a
  have done := Proof.impElim (Proof.impElim (iterate steps a table j t j) old) no
  have state := Proof.conjLeft done
  have data := Proof.conjRight done
  have passed : Proof Δ (Inputs.passes q (fst u) x) :=
    .conjLeft (.conjLeft (.conjLeft (.conjLeft (.conjLeft state))))
  have le := Proof.impElim (PRA.under P (.conjRight data)) assumeEq
  exact .conjIntro state (.conjIntro (.conjLeft data) (.impIntro (.impElim (PRA.under P no)
    (.impElim (Inputs.monotone q j x (.binary .sub (fst u) j))
      ((mapTwo (Inputs.check q) le (.refl x)).eqTrans (PRA.under P passed))))))

end DispatchAll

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
