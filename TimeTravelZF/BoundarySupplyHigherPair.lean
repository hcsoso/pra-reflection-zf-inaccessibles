import TimeTravelZF.BoundarySupplyHigherSites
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

def quoted (α υ : Nat) : Term n := val (Source.Quote.form (instanceForm α υ))

def denial (α υ : Nat) : Term n := tagTerm 8 (formulaAt α υ)

def quoteEq (α υ : Nat) :
    Proof Δ (.eq (quoted α υ)
      (joinCode 9 (joinCode 2 (.numeral α) (.numeral υ)) (denial α υ))) :=
  Library.Encode.tag 9 (Library.Encode.join
    (Library.Encode.tag 2 (Library.Encode.join (numeralEquation Library.Encode.args α)
      (numeralEquation Library.Encode.args υ)))
    (Library.Encode.tag 8 (Library.Encode.tag 10
      (Library.Encode.ident (Source.Quote.form (higherBody α υ))))))

def component (use : Proof Δ (Context.usable N p s log w (quoted α υ) x c)) :
    Proof Δ (Context.usable N p s log w (denial α υ) (TreeScan.rhs x) (TreeScan.rhs c)) := by
  have pair₁ := ProofTree.relabel (.refl _) (quoteEq α υ) (.refl _) (Proof.conjLeft use)
  have right := Proof.conjRight (.conjRight (ProofTree.split pair₁))
  exact Context.changeEnv (.conjRight use) (Context.useExact
    (ProofTree.relabel (.refl _) (pairFields.right _ _) (.refl _) right))

def single (x : Term n) := TreeScan.push x .zero

def singletonRows (use : Proof Δ (Context.usable N p s log w (quoted α υ) x c)) :
    Proof Δ (Context.checks N p s log w (single (denial α υ))
      (single (TreeScan.rhs x)) (single (TreeScan.rhs c))) :=
  Context.add (Context.empty _ _ _ _ _) (component use)

def atInstance (k α υ : Nat) (driver : Program 3) (g i q log w x t : Term n) :=
  let row := here k driver g i
  Context.usable (header g).budget q (snapshot k row.log row.board) log w (quoted α υ) x t

def instanceHead (rows : Proof Δ (rowsAt k driver g i q log w
      (TreeScan.push (quoted α υ) ctx) xs cs)) :
    Proof Δ (atInstance k α υ driver g i q log w (Env.get xs .zero) (Env.get cs .zero)) :=
  Context.take (Inputs.change (Env.first _ _) (.refl _) (.refl _)
    (Inputs.atRow rows (Grid.inside (lookupFirst _ _))))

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
