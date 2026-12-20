import TimeTravelZF.BoundaryTIProvenanceFrozenTable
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

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)


namespace Blocked
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded (Model)
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open TimeTravelZF.Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen renaming departure → jumpResult, stored → savedJournal
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (dataAt finalAt forceNumber reject)
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming policyAt → branchPolicy
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck
variable {sites₀ : List (Aux.F × Aux.Num)}
variable {M : Model}


open TimeTravelZF.SiteEngine.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Binder renaming descend → nextBinder
open TimeTravelZF.SiteEngine.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Instance (sendNumber)
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Services renaming respond → respondNumber
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers renaming reject → rejectAdvance

def witness (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (Γ : Aux.Ctx) (A : Aux.F) : Entry sites₀ M k init rest scanner where
  key := Numeric.Menu.siteKey scanner Γ A
  reply := Numeric.witnessCode Γ A
  correct := by
    intro m Ξ fallback u S hit route
    have ok := (Numeric.Menu.detect scanner Γ A (subject u) (Read.context u)).take
      ((gateEq _ _).symmEq.eqTrans hit)
    have data := Proof.conjRight ok
    have top := Proof.refl (Δ := Ξ) (Numeric.Menu.binderRows Γ A u)
    refine rejectAdvance (v := Numeric.Menu.binderRows Γ A u) S.last
      (.conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinSelf _)))
    refine nextBinder sites₀ M (A₀ := A) (Γ := Γ) (Proof.conjLeft ok) (.conjLeft S.last)
      (.conjLeft data) (.conjLeft (.conjRight data)) (.conjRight (.conjRight data)) ?_
    intro i v g reg
    exact (route i v g reg).eqTrans (Numeric.witnessEq Γ A i v g reg _ _ _ _ _ _ _ _)

def instanceAt (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Aux.F) (t₀ : Aux.Num) : Entry sites₀ M k init rest scanner where
  key := Numeric.ApplyNumber.siteKey A t₀
  reply := Numeric.ApplyNumber.replyCode A t₀
  correct := by
    intro m Ξ fallback u S hit route
    have sent := sendNumber sites₀ M A t₀ (.conjLeft S.last) hit route
    have stamp := leftField (leftField (Proof.refl (Δ := Ξ) (Numeric.ApplyNumber.beginAt A t₀ u)))
    have out := respondNumber (u := fst (Numeric.ApplyNumber.beginAt A t₀ u)) sent (.refl _) S.miss
    have adapt := Proof.conjRight out
    apply Proof.impElim S.deny
    refine forceNumber S.ready S.saved S.last (.conjIntro (.conjLeft out) (.impIntro ?_))
    have step := Proof.impElim (PRA.under _ adapt) (.logical (.premise .zero))
    exact .conjIntro (.conjLeft step) (replaceBound (.refl _) (PRA.under _ stamp)
      (withinPrev (Proof.conjRight step)))

open Numeric.Menu (Key atSite)

def onKey (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3) :
    Key → Entry sites₀ M k init rest scanner
  | .bind g A => witness M k init rest scanner g A
  | .applyAt A t => instanceAt M k init rest scanner A t

variable (base : Entry sites₀ M k init rest scanner)
def insert (row : Key) := first (onKey (sites₀ := sites₀) M k init rest scanner row) base

def build (rows : List Key) : Entry sites₀ M k init rest scanner :=
  rows.foldr (fun row next => insert next row) base

def retains (rows : List Key) (h : Proof Δ (enabledAt (Numeric.Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Numeric.Menu.gate (build base rows).key) u) := by
  match rows with
  | [] => exact h
  | r :: tail => exact back (onKey (sites₀ := sites₀) M k init rest scanner r) (build base tail) (retains tail h)
termination_by structural rows

def covers {row : Key} (rows : List Key) (mem : row ∈ rows)
    (hit : Proof Δ (enabledAt (Numeric.Menu.gate (onKey (sites₀ := sites₀) M k init rest scanner row).key) u)) :
    Proof Δ (enabledAt (Numeric.Menu.gate (build base rows).key) u) := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem)
  | r :: tail =>
    by_cases e : row = r
    · subst r
      exact front (onKey (sites₀ := sites₀) M k init rest scanner row) (build base tail) hit
    · exact back (onKey (sites₀ := sites₀) M k init rest scanner r) (build base tail) (covers tail ((List.mem_cons.mp mem).resolve_left e) hit)
termination_by structural rows

end Blocked
end Table

end OrdinaryRoute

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
