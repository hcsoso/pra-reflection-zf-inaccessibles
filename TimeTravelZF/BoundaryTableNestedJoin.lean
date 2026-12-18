import TimeTravelZF.BoundaryTableNestedSourceStep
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
variable {dst : Term n}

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

/-- Retain the precise call and the initiating branch while a service
takes control. The payload alone need not determine the source site. -/
def waiting (call origin : Term n) := tagged 8 (pair call origin)

namespace Join

/-- Rebuild the selected certificate at the common frame. Neither the
payload nor the formula changes, even beneath a nested binder. -/
def aligned (w ctx xs cs f : Term n) :=
  let c := Inputs.pick ctx cs f
  Path.Retain.rebuild .zero w f (Inputs.pick ctx xs f) c .zero (owner c) f

def align (old : Proof Δ (valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (archived k N table p b log bound w f (Inputs.pick ctx xs f) (aligned w ctx xs cs f)) := by
  have e := Shelf.select old hit
  exact Path.Retain.PhysicalReturn.reframe (.conjRight e) (.conjLeft e)

def value (ctx xs a b : Term n) :=
  evidencePair (Inputs.pick ctx xs a) (Inputs.pick ctx xs b)

def cert (w ctx xs cs a b : Term n) :=
  TreeScan.node (Cert.header (targetJoin a b) (value ctx xs a b) w .zero)
    (aligned w ctx xs cs a) (aligned w ctx xs cs b)

def context (ctx a b : Term n) := TreeScan.push (targetJoin a b) ctx
def values (ctx xs a b : Term n) := TreeScan.push (value ctx xs a b) xs
def trees (w ctx xs cs a b : Term n) := TreeScan.push (cert w ctx xs cs a b) cs

def assemble (old : Proof Δ (valid k N table p v log bound w ctx xs cs))
    (ha : Proof Δ (mem ctx a)) (hb : Proof Δ (mem ctx b)) :
    Proof Δ (valid k N table p v log bound w (context ctx a b)
      (values ctx xs a b) (trees w ctx xs cs a b)) :=
  Shelf.insert old (Nested.combine .zero (align old ha) (align old hb))

def joinKey (w ctx xs cs a b : Term n) :=
  selectedKey (context ctx a b) (trees w ctx xs cs a b) (targetJoin a b)

def requestFor (pc x w ctx xs cs log shelf a b : Term n) :=
  Path.pick (Annotation.left (note (joinKey w ctx xs cs a b)))
    (waiting (Control.callState (context ctx a b) (trees w ctx xs cs a b) (targetJoin a b) log shelf) (branch pc x w ctx xs cs log shelf))
    (Control.callState (context ctx a b) (trees w ctx xs cs a b) (targetJoin a b) log shelf)

end Join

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
