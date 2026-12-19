import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterArithmeticLoop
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
namespace ArithmeticLeaf
open Ledger
open Path.Retain
open Library.Encode (ident)
variable {aa bb : Aux.Num} {eqn : Aux.Equation}

open TreeScan.Library (startAt)
open Theory.Compile.TowerReplay (rules start)
open Forward (tickets)

def atSite (z : Site) := Stock.collect z.tree z.gamma

theorem included {s z : Site} {p : List Bool} (path : Reach s p z) :
    atSite z ⊆ atSite s := by
  induction path with
  | here => exact List.Subset.refl _
  | left _ ih => exact fun _ e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun _ e => List.mem_append_right _ (ih e)
  | keep _ ih | unpack _ ih | obj _ ih | num _ ih => exact ih

def catalogue (k : Nat) := Stock.sourceStock ++ (atSite (Theory.Compile.TowerReplay.start k.pred) ++
  (List.range 13).flatMap (fun idx => atSite (startAt idx)))

theorem valid (k : Nat) : Stock.Valid (catalogue k) := by
  refine Stock.append Stock.sourceValid (Stock.append
    (Stock.collectValid (Theory.Compile.TowerReplay.valid k.pred).2) ?_)
  intro e mem
  obtain ⟨i,lt,h⟩ := List.mem_flatMap.mp mem
  exact Stock.collectValid (Library.fixedValid i (List.mem_range.mp lt)).2 e h

/-- Keep the original path available for the next table of terminal rules. -/
def Located (k : Nat) (z : Site) :=
  (∃ p, Reach (Theory.Compile.TowerReplay.start k.pred) p z) ∨ (∃ i p, i < 13 ∧ Reach (startAt i) p z)

theorem listed {z : Site} (loc : Located k z) : atSite z ⊆ catalogue k := by
  intro e mem
  apply List.mem_append_right
  rcases loc with ⟨p,h⟩ | ⟨i,p,lt,h⟩
  · exact List.mem_append_left _ (included h mem)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,included h mem⟩)

theorem leafMem {z : Site} (loc : Located k z) (arith : Stock.arithmetic z.tree = true) :
    (⟨z.tree,z.gamma⟩ : Stock.Entry) ∈ catalogue k := by
  apply listed loc
  obtain ⟨t,o,m,g⟩ := z
  cases t <;> first | exact List.mem_cons_self .. | exact False.elim (Bool.false_ne_true arith)

variable (base : Menu.Entry k init (extra rest) (rules k.pred))
def complete := compile base (catalogue k) (valid k)

def catalogueReply := Menu.policyReply (complete base).entry

def miss {R₀ : Formula n} (e : Stock.Entry) (mem : e ∈ catalogue k)
    (old : Proof Δ (atBranch k init (tickets (extra rest)) (catalogueReply base) (rules k.pred) a table u))
    (off : Proof Δ (Menu.exhausted (complete base).entry u))
    (site : Proof Δ (matchesAt e (Read.subject u) (Read.context u))) : Proof Δ R₀ :=
  .absurd (.impElim (Proof.conjRight off) (Menu.retains (complete base).entry (Menu.catalogue k)
    ((complete base).covers e mem old site)))

def remaining (t : Aux.Tree) := Menu.remaining t ∧ Stock.arithmetic t = false

def eliminate {z : Site} {R₀ : Formula n}
    (old : Proof Δ (atBranch k init (tickets (extra rest)) (catalogueReply base) (rules k.pred) a table u))
    (off : Proof Δ (Menu.exhausted (complete base).entry u))
    (at₀ : Quoted.At k Δ u z) (loc : Located k z)
    (more : remaining z.tree → Proof Δ R₀) : Proof Δ R₀ := by
  have num : Menu.atSite z ⊆ Menu.catalogue k := by
    rcases loc with ⟨p,h⟩ | ⟨i,p,lt,h⟩
    · exact Menu.tower h
    · exact Menu.ordinary lt h
  apply Menu.dispatch (complete base).entry at₀ num (.conjLeft off) (.conjRight off)
  intro rem
  cases h : Stock.arithmetic z.tree with
  | false => exact more ⟨rem,h⟩
  | true => exact miss base _ (leafMem loc h) old off (.conjIntro at₀.eq at₀.same.symmEq)

end ArithmeticLeaf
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
