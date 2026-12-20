import TimeTravelZF.BoundaryTIProvenanceFrozenSiteList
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


structure Situation (sites₀ : List (Aux.F × Aux.Num)) (M : Model) (k : Nat) (init : Program 1) (rest scanner fallback : Program 3)
    (Δ : List (Formula n)) (u : Term n) where
  p : Term n
  src : Row n
  labels : Term n
  base : Term n
  aux : Term n
  tab : Term n
  idx : Term n
  ready : Proof Δ (Restart.available k (History.header (M.input k p)) src labels)
  saved : Proof Δ (savedJournal M k scanner p base)
  last : Proof Δ (finalAt M k init (ticketAt sites₀ (tickets rest)) (continueAt sites₀ k fallback) scanner
    (dataAt p src labels base aux) tab u)
  miss : Proof Δ (Inputs.passes (blockCheck k
    (branchPolicy M k init (ticketAt sites₀ (tickets rest)) (continueAt sites₀ k fallback)))
    idx (Packed.input M k (dataAt p src labels base aux))).neg
  deny : Proof Δ (jumpResult M k scanner p tab src.tape).neg

def Situation.under (S : Situation sites₀ M k init rest scanner fallback Δ u) (P : Formula n) :
    Situation sites₀ M k init rest scanner fallback (P :: Δ) u :=
  ⟨S.p,S.src,S.labels,S.base,S.aux,S.tab,S.idx,PRA.under P S.ready,PRA.under P S.saved,
    PRA.under P S.last,PRA.under P S.miss,PRA.under P S.deny⟩

structure Entry (sites₀ : List (Aux.F × Aux.Num)) (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3) where
  key : Program 2
  reply : Program 3
  correct : ∀ {m : Nat} {Ξ : List (Formula m)} {fallback : Program 3} {u : Term m},
    Situation sites₀ M k init rest scanner fallback Ξ u →
    Proof Ξ (enabledAt (Numeric.Menu.gate key) u) →
    Routes Ξ u fallback reply → Proof Ξ .falsum

variable (L₀ R₀ : Entry sites₀ M k init rest scanner)

def combined := Program.ifOne L₀.key L₀.key R₀.key
def physical := Program.ifOne (Numeric.Menu.test L₀.key) L₀.reply R₀.reply
def bypass (miss : Proof Δ (enabledAt (Numeric.Menu.gate L₀.key) u).neg) :
    Proof Δ (.eq (.unary (Numeric.Menu.gate (combined L₀ R₀)) u) (.unary (Numeric.Menu.gate R₀.key) u)) := by
  have neg : Proof Δ (Formula.eq (.binary L₀.key (subject u) (Read.context u)) .one).neg :=
    .impIntro (.impElim (PRA.under _ miss) ((gateEq _ _).eqTrans assumeEq))
  exact (gateEq _ _).eqTrans (selectNo neg (gateEq _ _).symmEq)

def front (yes : Proof Δ (enabledAt (Numeric.Menu.gate L₀.key) u)) :
    Proof Δ (enabledAt (Numeric.Menu.gate (combined L₀ R₀)) u) := by
  have hit := (gateEq _ _).symmEq.eqTrans yes
  exact (gateEq _ _).eqTrans (selectYes hit hit)

def back (yes : Proof Δ (enabledAt (Numeric.Menu.gate R₀.key) u)) :
    Proof Δ (enabledAt (Numeric.Menu.gate (combined L₀ R₀)) u) := by
  let P := enabledAt (Numeric.Menu.gate L₀.key) u
  refine TreeScan.Orient.split P (front L₀ R₀ (.logical (.premise .zero))) ?_
  exact (bypass L₀ R₀ (.logical (.premise .zero))).eqTrans (PRA.under P.neg yes)

def routesLeft (route : Routes Δ u fallback (physical L₀ R₀))
    (yes : Proof Δ (enabledAt (Numeric.Menu.gate L₀.key) u)) :
    Routes Δ u fallback L₀.reply := fun i v g r =>
  (route i v g r).eqTrans (selectYes ((Numeric.Menu.agrees _ _ _ _ _ _).eqTrans yes) (.refl _))

def routesRight (route : Routes Δ u fallback (physical L₀ R₀))
    (miss : Proof Δ (enabledAt (Numeric.Menu.gate L₀.key) u).neg) :
    Routes Δ u fallback R₀.reply := by
  intro i v g r
  have neg : Proof Δ (Formula.eq (.app (Numeric.Menu.test L₀.key) (Numeric.Menu.arguments u i v g r)) .one).neg :=
    .impIntro (.impElim (PRA.under _ miss) ((Numeric.Menu.agrees _ _ _ _ _ _).symmEq.eqTrans assumeEq))
  exact (route i v g r).eqTrans (selectNo neg (.refl _))


def first : Entry sites₀ M k init rest scanner where
  key := combined L₀ R₀
  reply := physical L₀ R₀
  correct := by
    intro m Ξ fallback u S hit route
    let P := enabledAt (Numeric.Menu.gate L₀.key) u
    refine TreeScan.Orient.split P ?_ ?_
    · have yes : Proof (P :: Ξ) P := .logical (.premise .zero)
      exact L₀.correct (S.under P) yes (routesLeft L₀ R₀ (underRoute P route) yes)
    · have miss : Proof (P.neg :: Ξ) P.neg := .logical (.premise .zero)
      have yes := (bypass L₀ R₀ miss).symmEq.eqTrans (PRA.under P.neg hit)
      exact R₀.correct (S.under P.neg) yes (routesRight L₀ R₀ (underRoute P.neg route) miss)

def silent (S : Situation sites₀ M k init rest scanner L₀.reply Δ u) :
    Proof Δ (enabledAt (Numeric.Menu.gate L₀.key) u).neg :=
  .impIntro (L₀.correct (S.under _) (.logical (.premise .zero)) (fun _ _ _ _ => .refl _))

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
