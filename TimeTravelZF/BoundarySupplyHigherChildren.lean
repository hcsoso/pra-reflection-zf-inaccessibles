import TimeTravelZF.BoundarySupplyHigherOpen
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

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)


def three (x tail : Term n) :=
  TreeScan.push (TreeScan.lhs x) (TreeScan.push (TreeScan.lhs (TreeScan.rhs x))
    (TreeScan.push (TreeScan.rhs (TreeScan.rhs x)) tail))

def atoms (α υ : Nat) (tail : Term n) :=
  TreeScan.push (joinCode 2 .zero (.numeral (υ+1))) (TreeScan.push (tagTerm 3 .zero)
    (TreeScan.push (joinCode 2 (.numeral (α+1)) .zero) tail))

def atomsEq (α υ : Nat) (Γ : Aux.Ctx) :
    Proof Δ (.eq (val (Source.Quote.contextP (nextContext α υ Γ)))
      (atoms α υ (val (Source.Quote.contextP (Γ.map Aux.F.lift))))) :=
  Library.Encode.cons
    (Library.Encode.tag 2 (Library.Encode.join (numeralEquation Library.Encode.args 0)
      (numeralEquation Library.Encode.args (υ+1))))
    (Library.Encode.cons (Library.Encode.tag 3 (numeralEquation Library.Encode.args 0))
      (Library.Encode.cons (Library.Encode.tag 2 (Library.Encode.join
        (numeralEquation Library.Encode.args (α+1)) (numeralEquation Library.Encode.args 0)))
        (Library.Encode.ident (Source.Quote.contextP (Γ.map Aux.F.lift)))))

def enterHigher (shape : Proof Δ (.eq f (formulaAt α υ)))
    (saved : Proof Δ (checkedAt N p s log L w f x c))
    (tail : Proof Δ (aligned N p s log L (Env.extended false w (TreeScan.lhs x)) ctx xs cs)) :
    Proof Δ (aligned N p s log L (Env.extended false w (TreeScan.lhs x))
      (atoms α υ ctx) (three (TreeScan.rhs x) xs) (three (TreeScan.lhs c) cs)) := by
  have pair₁ := splitPair (bodyCode α υ) (opened shape saved)
  have pair₂ := splitPair (.refl _) (Proof.conjRight pair₁)
  exact prepend (.conjLeft pair₁) (prepend (.conjLeft pair₂) (prepend (.conjRight pair₂) tail))

end Control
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
