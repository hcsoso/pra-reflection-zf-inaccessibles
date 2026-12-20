import TimeTravelZF.BoundaryTIProvenanceFrozenCombined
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


open Ledger
open TimeTravelZF.Inaccessible.Induction.Transfer
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (Listed)
open TreeScan.Library
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {book : TimeTravelZF.Inaccessible.Induction.Transfer.Book} {site : Site}
namespace Complete
set_option maxHeartbeats 1200000
variable (base : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)

open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (terminalLeaf)

def direct4 (h : Proof Δ (Numeric.FreshBank.enabled (Read.subject u) (Read.context u))) : Proof Δ (Hit base u) :=
  from4 base (Blocked.front (Bank.handler M k init (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)) (scanner)) (stage3 base)
    (Numeric.FreshBank.recognized h))

def direct5 (h : Proof Δ (ruleAt Numeric.Common.rule Replace.scanner u)) : Proof Δ (Hit base u) :=
  from5 base (Blocked.front (Roof.handler M k init (Numeric.FreshBank.plan (k) (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))) (scanner)) (stage4 base)
    (Numeric.Common.recognized (k := k) (init := init) (rest := (Numeric.FreshBank.plan (k) (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))) (scanner := scanner) h))

def direct8 (h : Proof Δ (ruleAt (Numeric.GraphLeaf.Direct.Rule.test .edge) Replace.scanner u)) : Proof Δ (Hit base u) :=
  from8 base (Blocked.front (GraphSource.handler .edge M k init (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan (k) (Numeric.FreshBank.plan (k) (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (scanner)) (stage7 base)
    (Numeric.GraphLeaf.Direct.Rule.recognized (k := k) (init := init) (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan (k) (Numeric.FreshBank.plan (k) (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (scanner := scanner) .edge h))

def direct9 (h : Proof Δ (ruleAt (Numeric.GraphLeaf.Direct.Rule.test .trans) Replace.scanner u)) : Proof Δ (Hit base u) :=
  from9 base (Blocked.front (GraphSource.handler .trans M k init (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan (k) (Numeric.FreshBank.plan (k) (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (scanner)) (stage8 base)
    (Numeric.GraphLeaf.Direct.Rule.recognized (k := k) (init := init) (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan (k) (Numeric.FreshBank.plan (k) (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (scanner := scanner) .trans h))

open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry renaming register → checkedRegister, advanced → advancedAt
def terminalHit {driver : Program 3}
    (eq : M.catalogue = Volume.bodies book)
    (old : Proof Δ (checkedRegister M k init driver fallback scanner a table u))
    (loc : Listed k book site) (at₀ : Quoted.At k Δ u site) (rem : terminalLeaf site.tree) :
    Proof Δ (Hit base u) := by
  obtain ⟨tree,o,d,Γ⟩ := site
  cases tree
  case commonRoof => exact direct5 base (Numeric.Common.quoted at₀)
  case bankExists => exact direct4 base (Numeric.FreshBank.quoted at₀)
  case regular x y =>
    exact from1 base (Regular.accepts (rest := rest) (stage0 base) (op := ⟨x,y⟩) loc at₀)
  case least x y =>
    exact from0 base (Least.accepts (rest := rest) base (op := ⟨x,y⟩) eq loc at₀)
  case rowUp x y z =>
    exact from2 base (UpRow.accepts (rest := rest) (stage1 base) (op := ⟨x,y,z⟩) loc at₀)
  case bankSupply x y =>
    exact from3 base (SupplyRow.accepts (rest := (Numeric.UpRow.plan rest)) (stage2 base) (op := ⟨x,y⟩) loc at₀)
  case bankMember x y =>
    exact from6 base (DownLeaf.accepts (rest := (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) (stage5 base) (op := .bank x y) loc at₀)
  case rowDown x y z =>
    exact from6 base (DownLeaf.accepts (rest := (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))) (stage5 base) (op := .down x y z) loc at₀)
  case predCases x =>
    exact from7 base (GapLeaf.accepts (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 base) (op := .split x) loc at₀)
  case makeGap x y =>
    exact from7 base (GapLeaf.accepts (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 base) (op := .make x y) loc at₀)
  case readGap x y =>
    exact from7 base (GapLeaf.accepts (rest := (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest)))))) (stage6 base) (op := .read x y) loc at₀)
  case trans i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .trans i j l) loc at₀)
  case edge i j =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .edge i j) loc at₀)
  case cover i j =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .cover i j) loc at₀)
  case refl i =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .refl i) loc at₀)
  case eqCoord i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .coord i j l) loc at₀)
  case eqMember i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .left i j l) loc at₀)
  case eqContainer i j l =>
    exact from10 base (GraphLeaf.accepts (rest := (Numeric.GapLeaf.plan (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))) (stage9 base) (op := .right i j l) loc at₀)
  case calculate | nonzero | rowEq =>
    exact fromStock base ((stock base).covers _
      (ArithmeticLeaf.inStock loc rfl) old (.conjIntro at₀.eq at₀.same.symmEq))
  all_goals exact False.elim rem

end Complete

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
