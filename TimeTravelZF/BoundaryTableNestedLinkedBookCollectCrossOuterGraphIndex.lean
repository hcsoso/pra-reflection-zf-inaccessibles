import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphHandler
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
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace GraphLeaf
set_option maxHeartbeats 250000
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)

open TreeScan.Library (advance paths startAt)
open Theory.Compile.TowerReplay (rules)

namespace Index

def sites (s : Site) := (paths s.tree).map (fun p => p.foldl Library.advance s)
def roots (k : Nat) := sites (Theory.Compile.TowerReplay.start k.pred) ++
  (List.range 13).flatMap (fun j => sites (startAt j))

theorem memSites {s z : Site} {p : List Bool} (path : Reach s p z) : z ∈ sites s :=
  List.mem_map.mpr ⟨p,path.mem,path.read⟩

theorem memRoots {z : Site} (loc : ArithmeticLeaf.Located k z) : z ∈ roots k := by
  rcases loc with ⟨p,h⟩ | ⟨i,p,lt,h⟩
  · exact List.mem_append_left _ (memSites h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,memSites h⟩)

variable {Key : Type} (extract : Site → Option Key)
def keys (k : Nat) := (roots k).filterMap extract

theorem found {z : Site} {key : Key} (loc : ArithmeticLeaf.Located k z) (eq : extract z = some key) :
    key ∈ keys extract k :=
  List.mem_filterMap.mpr ⟨z,memRoots loc,eq⟩

variable (base : Menu.Entry k init rest scanner)
    (load : Key → Menu.Entry k init rest scanner)

def build (rows : List Key) :=
  rows.foldr (fun r acc => Menu.first (load r) acc) base

def retains (rows : List Key) (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (build base load rows).key) u) := by
  match rows with
  | [] => exact hit
  | _ :: tail => exact Menu.back _ (build base load tail) (retains tail hit)
termination_by structural rows

def covers [DecidableEq Key] {row : Key} (rows : List Key) (mem₀ : row ∈ rows)
    (hit : Proof Δ (enabledAt (Menu.gate (load row).key) u)) :
    Proof Δ (enabledAt (Menu.gate (build base load rows).key) u) := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem₀)
  | r :: tail =>
    by_cases eq : row = r
    · subst r
      exact Menu.front _ (build base load tail) hit
    · exact Menu.back _ (build base load tail) (covers tail ((List.mem_cons.mp mem₀).resolve_left eq) hit)
termination_by structural rows

end Index

def keepBase (base : Menu.Entry k init (extra rest) scanner)
    (rows : List Stock.Entry) (ok : Stock.Valid rows)
    (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) :
    Proof Δ (enabledAt (Menu.gate (ArithmeticLeaf.compile base rows ok).entry.key) u) := by
  match rows with
  | [] => exact hit
  | r :: tail =>
    have good : Stock.Valid tail := fun e h => ok e (List.mem_cons_of_mem r h)
    exact Menu.back (ArithmeticLeaf.single k init rest scanner r (ok r (List.mem_cons_self ..))).entry
      (ArithmeticLeaf.compile base tail good).entry (keepBase base tail good hit)
termination_by structural rows

def keepCompiled (base : Menu.Entry k init (extra rest) (rules k.pred))
    (rows : List Stock.Entry) (ok : Stock.Valid rows)
    (off : Proof Δ (Menu.exhausted (ArithmeticLeaf.compile base rows ok).entry u))
    (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) {R₀ : Formula n} : Proof Δ R₀ :=
  .absurd (.impElim (.conjRight off) (Menu.retains (ArithmeticLeaf.compile base rows ok).entry
    (Menu.catalogue k) (keepBase base rows ok hit)))

def keepMenu (base : Menu.Entry k init (extra rest) (rules k.pred))
    (off : Proof Δ (Menu.exhausted (ArithmeticLeaf.complete base).entry u))
    (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) {R₀ : Formula n} : Proof Δ R₀ :=
  keepCompiled base (ArithmeticLeaf.catalogue k) (ArithmeticLeaf.valid k) off hit

end GraphLeaf
end Numeric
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
