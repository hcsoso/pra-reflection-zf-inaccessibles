import TimeTravelZF.BoundaryTableScreenLaw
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

namespace Fixed

def filterFormula : ZF.Formula :=
  Aux.test 0 (ZF.Formula.all ((ZF.Formula.mem 0 1).imp (.mem 0 3)))

def insertion := Aux.insertAt 0 3 filterFormula

def insertContext {k j : Nat} (hj : j ≤ k) :=
  (screenParts hj).1.neg :: screenContext k j

def insertLeftTree {k j : Nat} (hj : j ≤ k) :=
  match (screenParts hj).2.2 with
  | .cut _ positive _ => positive
  | t => t

def insertSite {k j : Nat} (hj : j ≤ k) : Site :=
  ⟨.cut insertion (insertLeftTree hj) (.insertFailures 0 3 filterFormula),
    j+4,0,insertContext hj⟩

def leafSite {k j : Nat} (hj : j ≤ k) : Site :=
  ⟨.insertFailures 0 3 filterFormula,j+4,0,insertion.neg :: insertContext hj⟩

theorem insertShape {k j : Nat} (hj : j ≤ k) :
    (screenParts hj).2.2 = (insertSite hj).tree := rfl

theorem insertPath {k j : Nat} (hj : j ≤ k) :
    Reach (Theory.Compile.TowerReplay.start k) (toChild k j ++ [true]) (insertSite hj) :=
  (atChild hj).append (.right .here)

theorem leafPath {k j : Nat} (hj : j ≤ k) :
    Reach (Theory.Compile.TowerReplay.start k) ((toChild k j ++ [true]) ++ [true]) (leafSite hj) :=
  (insertPath hj).append (.right .here)

def insertFormula : Term n := val (Source.Quote.form insertion)
def insertLeft {k j : Nat} (hj : j ≤ k) : Term n :=
  Library.Encode.raw (insertLeftTree hj) (insertion :: insertContext hj)
def insertCell {k j : Nat} (hj : j ≤ k) : Term n :=
  cutCell insertFormula (val (Source.Quote.contextP (insertContext hj)))
    (insertLeft hj) (code (leafSite hj))

def insertEq {k j : Nat} (hj : j ≤ k) :
    Proof Δ (.eq (screenRight hj) (insertCell hj)) := by
  unfold screenRight
  rw [insertShape hj]
  exact Library.Encode.two (Library.Encode.ident _) (Library.Encode.ident _)
    (Library.Encode.ident _) (Library.Encode.ident _)

def leafPC {k j : Nat} (hj : j ≤ k) (p : Term n) :=
  Term.binary skipLeft (.binary skipLeft (bookPC k p (toChild k j)) (screenLeft hj)) (insertLeft hj)

def leafPlaced {k j : Nat} (hj : j ≤ k) (p : Term n) :
    Proof Δ (Placement.part (sourceTable (k+1) p) (leafPC hj p) (code (leafSite hj))) := by
  have outer := adjust (screenEq hj) (placed (Δ := Δ) p (atChild hj))
  have inner := adjust (insertEq hj) (Placement.cut outer).right
  exact (Placement.cut inner).right

end Fixed
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
