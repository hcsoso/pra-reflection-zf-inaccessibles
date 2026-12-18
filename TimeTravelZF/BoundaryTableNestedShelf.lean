import TimeTravelZF.BoundaryTableNestedEraseLaw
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

def valid (k : Nat) (N table p b log bound y ctx xs cs : Term n) :=
  Parametric.Checked.checks (Nested.test k) N (Nested.world table p b)
    (snapshot k p b) (pair log bound) y ctx xs cs

def entry (k : Nat) (N table p b log bound y f x c : Term n) :=
  Formula.conj (archived k N table p b log bound (owner c) f x c) (equalEnv y (owner c))

def empty (k : Nat) (N table p b log bound y : Term n) :
    Proof Δ (valid k N table p b log bound y .zero .zero .zero) :=
  Inputs.initial _ _

def add (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (new : Proof Δ (entry k N table p b log bound y f x c)) :
    Proof Δ (valid k N table p b log bound y (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) :=
  Inputs.extend old (Parametric.Checked.give new)

def insert (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (new : Proof Δ (archived k N table p b log bound y f x c)) :
    Proof Δ (valid k N table p b log bound y (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) := by
  have e := (Parametric.ownerEq new).symmEq
  have h := mapOne bindings e
  exact add old (.conjIntro (Parametric.relabel e (.refl _) (.refl _) new)
    (.conjIntro (mapOne .leftCode h) (mapOne .rightCode h)))

def select (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (entry k N table p b log bound y f (Inputs.pick ctx xs f) (Inputs.pick ctx cs f)) :=
  Parametric.Checked.take (.conjRight (.conjRight (Inputs.select old hit)))

def restrict (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (valid k N table p b log bound y g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def rows (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (lift : ∀ {A : Formula n} {u f x c : Term n},
      Proof (A :: Δ) (archived k N table p b log bound u f x c) →
      Proof (A :: Δ) (archived k N table P V L H u f x c)) :
    Proof Δ (valid k N table P V L H y ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact Parametric.Checked.give (.conjIntro (lift (.conjLeft (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))) (.conjRight (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq))))

def reframe (eq : Proof Δ (equalEnv w y))
    (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table p b log bound w ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact Parametric.Checked.give (.conjIntro (.conjLeft (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq))) (.conjIntro
    ((Proof.conjLeft (PRA.under _ eq)).eqTrans (.conjLeft (.conjRight (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))))
    ((Proof.conjRight (PRA.under _ eq)).eqTrans (.conjRight (.conjRight (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))))))

def page (v : Term n) (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table (savedPage p v) b log bound y ctx xs cs) :=
  rows old (fun h => appendPage v h)

def extendLog (a : Term n) (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table p b (Travel.snoc log a) bound y ctx xs cs) :=
  rows old (fun h => appendLog a h)

def restoreAt (v a d pivot h z : Term n)
    (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table p (Merge.output k b v (Travel.fields a d pivot h z))
      log bound y ctx xs cs) :=
  rows old (fun h' => Nested.restore v a d pivot h z h')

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
