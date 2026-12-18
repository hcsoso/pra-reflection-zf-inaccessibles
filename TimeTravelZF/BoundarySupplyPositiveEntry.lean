import TimeTravelZF.BoundarySupplyPositiveRoot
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

namespace Positive
open Theory.Compile Aux.Boundary
variable {body : Term n}

open TreeScan.Library.Encode (cons zero)

def restTree (k : Nat) : Aux.Tree :=
  match interior k with
  | .witness _ child => child
  | t => t

def below (k : Nat) : Site :=
  ⟨restTree k,1,0,tower (localCollect 0) k :: (Theory.Compile.pages k).map Aux.F.lift⟩

theorem descend (k : Nat) : Reach (TowerReplay.start k) [false] (below k) :=
  .obj .here

def opcode (k : Nat) :
    Proof Δ (.eq (bookRoot k) (unaryCell 6 (matrix k) (bookContext k) (code (below k)))) := by
  have atRoot := TowerReplay.atSite (Δ := Δ) (k := k) Reach.here
  have ctx := cons (Library.Encode.tag 8 (Library.Encode.ident (Δ := Δ) (Source.Quote.form (assumption k))))
    (cons (Library.Encode.ident (Source.Quote.form (hypothesis k))) zero)
  exact atRoot.eqTrans (Library.Encode.one 6 (Library.Encode.ident (Source.Quote.form (tower (localCollect 0) k))) ctx
    (Library.Encode.ident (Source.Quote.addr (restTree k) (tower (localCollect 0) k :: (Theory.Compile.pages k).map Aux.F.lift))))

def address (k : Nat) (p : Term n) := Term.binary skipLeft .zero (SourceBudget.leftTree k p)

def placement (k : Nat) (p : Term n) :
    Proof Δ (Placement.part (sourceTable (k+1) p) (address k p) (code (below k))) := by
  have root := (Placement.cut (topSite (Δ := Δ) k p)).right
  have eq := mapOne tableCode (opcode (Δ := Δ) k)
  exact Placement.unary (u := tagTerm 6 (matrix k)) (ctx := bookContext k)
    (Placement.place (Placement.expand root eq))

end Positive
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
