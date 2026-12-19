import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchIndex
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
open Numeric.GraphLeaf.Index (keys found)
variable {j₀ : Nat}

namespace GraphLeaf
def loadAt (j₀ : Nat) (init : Program 1) (rest scanner : Program 3) (r : Numeric.GraphLeaf.Key) :
    Entry (j₀+1) init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) scanner :=
  if ok : r.1.tree.check r.2.1 r.2.2.1 r.2.2.2 = true then
    handler j₀ init rest scanner ok
  else Indexed.empty _ _ _ _

variable (base : Entry (j₀+1) init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) scanner)

def entries (k : Nat) :=
  Indexed.build base (loadAt j₀ init rest scanner) (keys Numeric.GraphLeaf.extract k)

def keep (k : Nat) (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (entries base k).key) u) :=
  Indexed.retains base _ _ hit

def available {op : Numeric.GraphLeaf.Step} {o m : Nat}
    (at₀ : Quoted.At k Δ u ⟨op.tree,o,m,Γ⟩)
    (loc : Numeric.ArithmeticLeaf.Located k ⟨op.tree,o,m,Γ⟩) :
    Proof Δ (enabledAt (Menu.gate (entries base k).key) u) := by
  have eq : Numeric.GraphLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  refine Indexed.covers base (loadAt j₀ init rest scanner) (keys Numeric.GraphLeaf.extract k)
    (found Numeric.GraphLeaf.extract loc eq) ?_
  have ok : op.tree.check o m Γ = true := at₀.valid.2
  unfold loadAt
  rw [dite_eq_left ok]
  exact Numeric.GraphLeaf.Step.recognized (k := j₀+1) (init := init) (rest := rest) (scanner := scanner) ok (.conjIntro at₀.eq at₀.same.symmEq)
end GraphLeaf

namespace GapLeaf
def loadAt (j₀ : Nat) (init : Program 1) (rest scanner : Program 3) (r : Numeric.GapLeaf.Key) :
    Entry (j₀+1) init (Numeric.GapLeaf.chain rest) scanner :=
  if ok : r.1.tree.check r.2.1 r.2.2.1 r.2.2.2 = true then
    handler j₀ init rest scanner ok
  else Indexed.empty _ _ _ _

variable (base : Entry (j₀+1) init (Numeric.GapLeaf.chain rest) scanner)

def entries (k : Nat) :=
  Indexed.build base (loadAt j₀ init rest scanner) (keys Numeric.GapLeaf.extract k)

def keep (k : Nat) (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (entries base k).key) u) :=
  Indexed.retains base _ _ hit

def available {op : Numeric.GapLeaf.Op} {o m : Nat}
    (at₀ : Quoted.At k Δ u ⟨op.tree,o,m,Γ⟩)
    (loc : Numeric.ArithmeticLeaf.Located k ⟨op.tree,o,m,Γ⟩) :
    Proof Δ (enabledAt (Menu.gate (entries base k).key) u) := by
  have eq : Numeric.GapLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  refine Indexed.covers base (loadAt j₀ init rest scanner) (keys Numeric.GapLeaf.extract k)
    (found Numeric.GapLeaf.extract loc eq) ?_
  have ok : op.tree.check o m Γ = true := at₀.valid.2
  unfold loadAt
  rw [dite_eq_left ok]
  exact Numeric.GapLeaf.Op.recognized (k := j₀+1) (init := init) (rest := rest) (scanner := scanner) ok (.conjIntro at₀.eq at₀.same.symmEq)
end GapLeaf

namespace DownLeaf
def loadAt (j₀ : Nat) (init : Program 1) (rest scanner : Program 3) (r : Numeric.DownLeaf.Key) :
    Entry (j₀+1) init (Numeric.DownLeaf.chain rest) scanner :=
  if ok : r.1.tree.check r.2.1 r.2.2.1 r.2.2.2 = true then
    handler j₀ init rest scanner ok
  else Indexed.empty _ _ _ _

variable (base : Entry (j₀+1) init (Numeric.DownLeaf.chain rest) scanner)

def entries (k : Nat) :=
  Indexed.build base (loadAt j₀ init rest scanner) (keys Numeric.DownLeaf.extract k)

def keep (k : Nat) (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (entries base k).key) u) :=
  Indexed.retains base _ _ hit

def available {op : Numeric.DownLeaf.Op} {o m : Nat}
    (at₀ : Quoted.At k Δ u ⟨op.tree,o,m,Γ⟩)
    (loc : Numeric.ArithmeticLeaf.Located k ⟨op.tree,o,m,Γ⟩) :
    Proof Δ (enabledAt (Menu.gate (entries base k).key) u) := by
  have eq : Numeric.DownLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  refine Indexed.covers base (loadAt j₀ init rest scanner) (keys Numeric.DownLeaf.extract k)
    (found Numeric.DownLeaf.extract loc eq) ?_
  have ok : op.tree.check o m Γ = true := at₀.valid.2
  unfold loadAt
  rw [dite_eq_left ok]
  exact Numeric.DownLeaf.Op.recognized (k := j₀+1) (init := init) (rest := rest) (scanner := scanner) ok (.conjIntro at₀.eq at₀.same.symmEq)
end DownLeaf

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
