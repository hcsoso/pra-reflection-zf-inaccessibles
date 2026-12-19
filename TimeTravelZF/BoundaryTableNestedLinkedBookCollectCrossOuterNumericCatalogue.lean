import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericInstance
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
namespace Menu
open TreeScan.Orient (selectYes selectNo)
open Forward (tickets)
open Read (subject)
variable {test₀ : Program 2}

open TreeScan.Library (startAt)
open Theory.Compile.TowerReplay (rules)

inductive Key where
  | bind (Γ : Aux.Ctx) (A : Aux.F)
  | applyAt (A : Aux.F) (t : Aux.Num)
  deriving DecidableEq

/-- The numerical binder changes the context in which any further
quotation is entered. Collect that context along with its body. -/
def keys : Aux.Tree → Aux.Ctx → List Key
  | .keep H t,_ => keys t H
  | .cut A l r,g => keys l (A :: g) ++ keys r (A.neg :: g)
  | .unpack A B t,g => keys t (A :: B :: g)
  | .witness A t,g => keys t (A :: g.map Aux.F.lift)
  | .witnessN A t,g => .bind g A :: keys t (A :: g.map Aux.F.liftN)
  | .instanceN A t _,_ => [.applyAt A t]
  | _,_ => []

def atSite (z : Site) := keys z.tree z.gamma

theorem included {s z : Site} {path : List Bool} (h : Reach s path z) :
    atSite z ⊆ atSite s := by
  induction h with
  | here => exact List.Subset.refl _
  | left _ ih => exact fun _ e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun _ e => List.mem_append_right _ (ih e)
  | num _ ih => exact fun _ e => List.mem_cons_of_mem _ (ih e)
  | keep _ ih | unpack _ ih | obj _ ih => exact ih

def catalogue (k : Nat) :=
  atSite (Theory.Compile.TowerReplay.start k.pred) ++
    (List.range 13).flatMap (fun idx => atSite (startAt idx))

theorem ordinary {idx : Nat} {z : Site} {path : List Bool} (lt : idx < 13)
    (h : Reach (startAt idx) path z) : atSite z ⊆ catalogue k :=
  fun _ e => List.mem_append_right _ (List.mem_flatMap.mpr ⟨idx,List.mem_range.mpr lt,included h e⟩)

theorem tower {z : Site} {path : List Bool}
    (h : Reach (Theory.Compile.TowerReplay.start k.pred) path z) : atSite z ⊆ catalogue k :=
  fun _ e => List.mem_append_left _ (included h e)

variable (base : Entry k init rest (rules k.pred))
def onKey (k : Nat) (init : Program 1) (rest : Program 3) : Key → Entry k init rest (rules k.pred)
  | .bind g A => witness k init rest (rules k.pred) g A
  | .applyAt A t => ApplyNumber.instanceEntry k init rest (rules k.pred) A t

def insert (row : Key) := first (onKey k init rest row) base

def build (rows : List Key) : Entry k init rest (rules k.pred) :=
  rows.foldr (fun row next => insert next row) base

def retains (rows : List Key) (h : Proof Δ (enabledAt (gate base.key) u)) :
    Proof Δ (enabledAt (gate (build base rows).key) u) := by
  match rows with
  | [] => exact h
  | _ :: tail => exact back _ (build base tail) (retains tail h)
termination_by structural rows

def covers {row : Key} (rows : List Key) (mem : row ∈ rows)
    (hit : Proof Δ (enabledAt (gate (onKey k init rest row).key) u)) :
    Proof Δ (enabledAt (gate (build base rows).key) u) := by
  match rows with
  | [] => exact False.elim (List.not_mem_nil mem)
  | r :: tail =>
    by_cases e : row = r
    · subst r
      exact front _ (build base tail) hit
    · exact back _ (build base tail) (covers tail ((List.mem_cons.mp mem).resolve_left e) hit)
termination_by structural rows

def available {o m : Nat} {t₀ : Aux.Tree}
    (at₀ : Quoted.At k Δ u ⟨.witnessN A₀ t₀,o,m,Γ⟩)
    (inBook : atSite ⟨.witnessN A₀ t₀,o,m,Γ⟩ ⊆ catalogue k) :
    Proof Δ (enabledAt (gate (build base (catalogue k)).key) u) :=
  covers base (row := .bind Γ A₀) (catalogue k)
    (inBook (List.mem_cons_self ..)) (recognized at₀)

def instanceAvailable {o m : Nat} {t₀ : Aux.Tree} {t : Aux.Num}
    (at₀ : Quoted.At k Δ u ⟨.instanceN A₀ t t₀,o,m,Γ⟩)
    (inBook : atSite ⟨.instanceN A₀ t t₀,o,m,Γ⟩ ⊆ catalogue k) :
    Proof Δ (enabledAt (gate (build base (catalogue k)).key) u) :=
  covers base (row := .applyAt A₀ t) (catalogue k)
    (inBook (List.mem_cons_self ..)) (ApplyNumber.recognized at₀)

end Menu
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
