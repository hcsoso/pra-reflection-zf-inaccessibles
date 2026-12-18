import TimeTravelZF.BoundaryTableNestedStore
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

variable {shelf : Term n}
namespace Store

variable {G : Term n}

def retag (ey : Proof Δ (.eq Y y)) (eg : Proof Δ (.eq G ctx))
    (ex : Proof Δ (.eq X xs)) (ec : Proof Δ (.eq C cs))
    (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table p b log bound Y G X C) := by
  have len := mapOne Lists.size eg
  have base := mapTwo .pairCode (Proof.refl (ProofTree.config N (Nested.world table p b)
    (snapshot k p b) (pair log bound))) ey
  have eq := mapTwo .pairCode base (mapTwo .pairCode eg (mapTwo .pairCode ex ec))
  exact .conjIntro (((mapOne Lists.size ex).eqTrans (.conjLeft old)).eqTrans len.symmEq)
    (.conjIntro (((mapOne Lists.size ec).eqTrans (.conjLeft (.conjRight old))).eqTrans len.symmEq)
      ((mapTwo (Inputs.check (Inputs.inspect (Parametric.Checked.test (Nested.test k))))
        len eq).eqTrans (.conjRight (.conjRight old))))

def fieldsAt (eq : Proof Δ (.eq a (Links.target t r))) :
    Proof Δ (.conj (.eq (frameOf a) (Annotation.frame t))
      (.conj (.eq (ctxOf a) (Links.context r)) (.eq (xsOf a) (Annotation.deps t)))) := by
  have site := leftField (rightField (rightField eq))
  have entry := leftField (rightField (rightField (rightField eq)))
  exact .conjIntro (rightField (rightField (rightField (rightField site))))
    (.conjIntro (leftField (rightField entry)) (leftField (rightField (rightField entry))))

def lookup (old : Proof Δ (holds k N table p log shelf))
    (hit : Proof Δ (Travel.slot log (address z) (Links.target (note z) (refAt (fst z))))) :
    Proof Δ (stored k N table p log shelf z) := by
  have row := read old (Grid.inside hit)
  have eq := fieldsAt (Inputs.value hit)
  exact retag (Proof.conjLeft eq).symmEq (Proof.conjLeft (Proof.conjRight eq)).symmEq
    (Proof.conjRight (Proof.conjRight eq)).symmEq (.refl _) (.conjRight row)

def selected (store : Proof Δ (holds k N table p log shelf))
    (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) :
    Proof Δ (stored k N table p log shelf (selectedKey ctx cs f)) := by
  have recovered := Proof.conjRight (fromContext old deny)
  have ticket := Proof.conjLeft (Proof.conjLeft recovered)
  exact lookup store (.conjLeft (.conjRight (.conjLeft (.conjRight ticket))))

def initial (k : Nat) (N table p : Term n) :
    Proof Δ (holds k N table p .zero .zero) :=
  .conjIntro (.refl _) ((mapTwo (Inputs.check (test k)) sizeNil (.refl _)).eqTrans (Inputs.empty _ _))

end Store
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
