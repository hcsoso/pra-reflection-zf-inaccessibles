import TimeTravelZF.BoundaryTIProvenanceFrozenDrawServices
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
open TimeTravelZF.SiteEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute renaming ticket → ticketAt, continuation → continueAt
variable {M : Model}


open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming state → journalState
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Services renaming respond → respondNumber

def Situation.already (S : Situation sites₀ M k init rest scanner fallback Δ u)
    (sent : Proof Δ (journalState M k init (ticketAt sites₀ (tickets rest)) (continueAt sites₀ k fallback)
      scanner (dataAt S.p S.src S.labels S.base S.aux) S.tab t))
    (stamp : Proof Δ (.eq (clock t) (.unary .succ (fst u)))) : Proof Δ .falsum := by
  have out := respondNumber (u := fst t) sent (.refl _) S.miss
  have adapt := Proof.conjRight out
  apply Proof.impElim S.deny
  refine forceNumber S.ready S.saved S.last (.conjIntro (.conjLeft out) (.impIntro ?_))
  have step := Proof.impElim (PRA.under _ adapt) (.logical (.premise .zero))
  exact .conjIntro (.conjLeft step) (replaceBound (.refl _) (PRA.under _ stamp)
    (withinPrev (Proof.conjRight step)))

namespace Indexed

def empty (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3) : Entry sites₀ M k init rest scanner where
  key := .zero 2
  reply := .zero 3
  correct := by
    intro m Ξ fallback₀ u _ hit _
    have yes := (gateEq _ _).symmEq.eqTrans hit
    have zero : Proof Ξ (.eq (.binary (.zero 2) (subject u) (Read.context u)) .zero) :=
      .equation (.zero _)
    exact .absurd (.impElim (Anchor.distinct 0 1 (by decide)) (zero.symmEq.eqTrans yes))

variable {Key : Type}
variable (base : Entry sites₀ M k init rest scanner)
    (load : Key → Entry sites₀ M k init rest scanner)

def build (rows : List Key) :=
  rows.foldr (fun r acc => Blocked.first (load r) acc) base

def retains (rows : List Key) (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (build base load rows).key) u) := by
  match rows with
  | [] => exact hit
  | _ :: tail => exact Blocked.back _ (build base load tail) (retains tail hit)
termination_by structural rows

def covers [DecidableEq Key] {row : Key} (rows : List Key) (mem₀ : row ∈ rows)
    (hit : Proof Δ (enabledAt (Menu.gate (load row).key) u)) :
    Proof Δ (enabledAt (Menu.gate (build base load rows).key) u) := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem₀)
  | r :: tail =>
    by_cases eq : row = r
    · subst r
      exact Blocked.front _ (build base load tail) hit
    · exact Blocked.back _ (build base load tail) (covers tail ((List.mem_cons.mp mem₀).resolve_left eq) hit)
termination_by structural rows

end Indexed

namespace ArithmeticLeaf
set_option maxHeartbeats 550000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.ArithmeticLeaf.Action} {o m : Nat} {eqn : Aux.Equation}
open TimeTravelZF.SiteEngine.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.ArithmeticLeaf renaming beginService → sendArithmeticLeaf
def handler (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : (op.tree eqn).check o m Γ = true) : Entry sites₀ M k init (Numeric.ArithmeticLeaf.extra rest) scanner where
  key := op.siteKey Γ eqn
  reply := op.replyCode
  correct := by
    intro m₀ Ξ fallback u S hit route
    have sent := sendArithmeticLeaf sites₀ M ok (.conjLeft S.last) hit route
    exact S.already sent (leftField (leftField (Proof.refl _)))
end ArithmeticLeaf

namespace DownLeaf
set_option maxHeartbeats 550000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.DownLeaf.Op} {o m : Nat} {eqn : Aux.Equation}
open TimeTravelZF.SiteEngine.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.DownLeaf renaming beginService → sendDownLeaf
def handler (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : (op.tree).check o m Γ = true) : Entry sites₀ M k init (Numeric.DownLeaf.chain rest) scanner where
  key := op.siteKey Γ
  reply := op.replyCode
  correct := by
    intro m₀ Ξ fallback u S hit route
    have sent := sendDownLeaf sites₀ M ok (.conjLeft S.last) hit route
    exact S.already sent (leftField (leftField (Proof.refl _)))
end DownLeaf

namespace GraphLeaf
set_option maxHeartbeats 650000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.GraphLeaf.Step} {o m : Nat}
open TimeTravelZF.SiteEngine.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.GraphLeaf renaming beginService → sendGraphLeaf
def handler (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : (op.tree).check o m Γ = true) : Entry sites₀ M k init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) scanner where
  key := op.siteKey Γ
  reply := op.replyCode
  correct := by
    intro m₀ Ξ fallback u S hit route
    have sent := sendGraphLeaf sites₀ M ok (.conjLeft S.last) hit route
    exact S.already sent (leftField (leftField (Proof.refl _)))
end GraphLeaf

namespace GraphSource
set_option maxHeartbeats 650000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.GraphLeaf.Direct.Rule} {o m : Nat}
open TimeTravelZF.SiteEngine.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.GraphSource renaming beginService → sendGraphSource
def handler (op : Numeric.GraphLeaf.Direct.Rule) (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3) :
    Entry sites₀ M k init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) scanner where
  key := op.siteKey
  reply := op.replyCode
  correct := by
    intro m₀ Ξ fallback u S hit route
    have sent := sendGraphSource sites₀ M (op := op) (.conjLeft S.last) hit route
    exact S.already sent (leftField (leftField (Proof.refl _)))
end GraphSource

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
