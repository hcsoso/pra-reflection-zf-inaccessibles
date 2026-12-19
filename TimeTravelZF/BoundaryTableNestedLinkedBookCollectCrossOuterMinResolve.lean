import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinHandler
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
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)





def listed (op : Op) := (op.predicate,op.term) ∈ Service.Least.Drawing.Route.Unified.catalog ∧
  op.predicate ∈ Minimum.Gate.catalog

instance (op : Op) : Decidable (listed op) := by unfold listed; infer_instance

def TowerCovered (k : Nat) := ∀ {op : Op} {o m : Nat} {Γ : Aux.Ctx} {path : List Bool},
  Reach (Theory.Compile.TowerReplay.start k.pred) path ⟨op.tree,o,m,Γ⟩ → listed op

theorem covered {op : Op} {o m : Nat} (tower : TowerCovered k)
    (loc : ArithmeticLeaf.Located k ⟨op.tree,o,m,Γ⟩) : listed op := by
  rcases loc with ⟨path,h⟩ | ⟨j,path,lt,h⟩
  · exact tower h
  · exact ⟨Service.Least.Drawing.Route.Unified.contains lt h,Minimum.Gate.contains lt h⟩

abbrev Key := Op × Nat × Nat × Aux.Ctx

def extract : Site → Option Key
  | ⟨.least b r,o,m,g⟩ => some (⟨b,r⟩,o,m,g)
  | _ => none

def load (k : Nat) (init : Program 1) (rest scanner : Program 3) (r : Key) :
    Menu.Entry k init (chain k rest) scanner :=
  if ok : r.1.tree.check r.2.1 r.2.2.1 r.2.2.2 = true ∧ listed r.1 then
    Op.handler k init rest scanner ok.1 ok.2.1 ok.2.2
  else Menu.empty k init (chain k rest) scanner (.zero 3)

variable (base : Menu.Entry k init (chain k rest) (rules k.pred))
def entries := GraphLeaf.Index.build base (load k init rest (rules k.pred)) (GraphLeaf.Index.keys extract k)

def recognizes {op : Op} {o m : Nat}
    (both : listed op)
    (at₀ : Quoted.At k Δ u ⟨op.tree,o,m,Γ⟩) :
    Proof Δ (enabledAt (Menu.gate (load k init rest (rules k.pred) (op,o,m,Γ)).key) u) := by
  have ok : op.tree.check o m Γ = true := at₀.valid.2
  unfold load
  rw [dite_eq_left (And.intro ok both)]
  exact Op.recognized ok both.1 both.2 (.conjIntro at₀.eq at₀.same.symmEq)

variable {R₀ : Formula n}


def installed := RegularLeaf.installed (entries base)
def exhausted (u : Term n) := Menu.exhausted (ArithmeticLeaf.complete (installed base)).entry u

def reject
    (off : Proof Δ (exhausted base u))
    (hit : Proof Δ (enabledAt (Menu.gate (entries base).key) u)) : Proof Δ R₀ :=
  RegularLeaf.keep (entries base) off hit

def keep
    (off : Proof Δ (exhausted base u))
    (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) : Proof Δ R₀ :=
  reject base off (GraphLeaf.Index.retains base (load k init rest (rules k.pred))
    (GraphLeaf.Index.keys extract k) hit)

def excludeOp (tower : TowerCovered k) {op : Op} {o m : Nat}
    (off : Proof Δ (exhausted base u))
    (at₀ : Quoted.At k Δ u ⟨op.tree,o,m,Γ⟩)
    (loc : ArithmeticLeaf.Located k ⟨op.tree,o,m,Γ⟩) : Proof Δ R₀ := by
  have eq : extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  exact reject base off (GraphLeaf.Index.covers base (load k init rest (rules k.pred))
    (GraphLeaf.Index.keys extract k) (GraphLeaf.Index.found extract loc eq) (recognizes (covered tower loc) at₀))

def pending : Aux.Tree → Prop
  | .insertFailures .. | .collection .. => True
  | _ => False

def Interiors (k : Nat) (Δ : List (Formula n)) (u : Term n) (R₀ : Formula n) :=
  ∀ {z : Site} {A : Formula n}, Quoted.At k (A :: Δ) u z →
    ArithmeticLeaf.Located k z → pending z.tree → Proof (A :: Δ) R₀

def resolve (tower : TowerCovered k)
    (old : Proof Δ (atBranch k init (tickets (chain k rest))
      (ArithmeticLeaf.catalogueReply (installed base)) (rules k.pred) a table u))
    (off : Proof Δ (exhausted base u))
    (leaf : ∀ {q : Program 3} (br : Replace.Branch q), FreshBank.remaining br →
      Proof Δ (.imp (ruleAt q Replace.scanner u) R₀))
    (more : Interiors k Δ u R₀) : Proof Δ R₀ := by
  apply RegularLeaf.resolve (entries base) old off leaf
  intro z A at₀ loc h
  obtain ⟨t,o,m,g⟩ := z
  cases t
  case least b r => exact excludeOp base tower (op := ⟨b,r⟩) (PRA.under A off) at₀ loc
  all_goals first | exact more at₀ loc trivial | exact False.elim h

def leastInPRA :
    Proof (n := 0) [] (.all (.all (.all (.all (Menu.law (ArithmeticLeaf.complete (installed base)).entry
      (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  Menu.loopInPRA _






end LeastLeaf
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
