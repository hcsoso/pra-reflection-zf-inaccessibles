import TimeTravelZF.BoundaryTableUnpack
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

open Lowering (cellP)

def located (N table pc b f : Term n) :=
  Formula.conj (Placement.part table pc f) (SourceBudget.funds N b f)

def descendOne (ins env sub : Program 2)
    (old : Proof Δ (located N table pc b (val (cellP 1 ins env sub (Source.Quote.lit 0))))) :
    Proof Δ (located N table pc b (val sub)) := by
  have eq := Library.Encode.cell (Δ := Δ) 1 (Library.Encode.ident ins)
    (Library.Encode.ident env) (Library.Encode.ident sub) Library.Encode.zero
  have site := movePart eq (Proof.conjLeft old)
  have paid := moveFunds eq (Proof.conjRight old)
  exact .conjIntro (Placement.unary site)
    (SourceBudget.savedChild paid (SourceBudget.unaryBounds (.refl _) (.conjRight paid)) (.refl _))

def descendKey (α υ depth nums : Nat) (Γ : Aux.Ctx) (next : Aux.Tree)
    (old : Proof Δ (located N table pc b (code (keySite α υ depth nums Γ next)))) :
    Proof Δ (located N table pc b (Library.Encode.raw (Aux.Replay.lower next (nextContext α υ Γ))
      (nextContext α υ Γ))) := by
  let P := Aux.F.prec 0 (υ+1)
  let R := Aux.F.roof 0
  let Q := Aux.F.prec (α+1) 0
  let src := sourceContext α υ Γ
  let tail := src.map Aux.F.lift
  let ctx := P :: R.conj Q :: tail
  let dst := nextContext α υ Γ
  let child := Aux.Replay.lower next dst
  let last := Aux.Tree.keep dst child
  let third := Aux.Tree.unpack R Q last
  let second := Aux.Tree.keep ctx third
  let first := Aux.Tree.unpack P (R.conj Q) second
  let key := Aux.Tree.witness (higherBody α υ) first
  have a := descendOne (Source.Quote.op key) (Source.Quote.contextP src) (Source.Quote.addr first (higherBody α υ :: tail)) old
  have b := descendOne (Source.Quote.op first) (Source.Quote.contextP (higherBody α υ :: tail))
    (Source.Quote.addr second (P :: R.conj Q :: higherBody α υ :: tail)) a
  have c := descendOne (Source.Quote.op second) (Source.Quote.contextP (P :: R.conj Q :: higherBody α υ :: tail))
    (Source.Quote.addr third ctx) b
  have d := descendOne (Source.Quote.op third) (Source.Quote.contextP ctx) (Source.Quote.addr last (R :: Q :: ctx)) c
  exact descendOne (Source.Quote.op last) (Source.Quote.contextP (R :: Q :: ctx)) (Source.Quote.addr child dst) d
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
