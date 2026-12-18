import TimeTravelZF.BoundaryTableLiftRows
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

namespace Retention

def tested (N table s log w f x c : Term n) :=
  Formula.conj (Parametric.valid ByTable.testAt N table s log w f x c)
    (Ledger.Physical.ok s c)

def prepend (item : Proof Δ (tested N table s log w f x c))
    (old : Proof Δ (both N table s log w ctx xs cs)) :
    Proof Δ (both N table s log w (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) :=
  .conjIntro (ByTable.extend (.conjLeft old) (.conjLeft item))
    (Ledger.Physical.add (.conjRight old) (.conjRight item))

def tail (old : Proof Δ (both N table s log w (TreeScan.push f ctx) (TreeScan.push x xs)
    (TreeScan.push c cs))) : Proof Δ (both N table s log w ctx xs cs) :=
  .conjIntro (Cert.Vault.Rows.tail (.conjLeft old)) (Cert.Vault.Rows.tail (.conjRight old))

def rewrite (eq : Proof Δ (.eq h ctx)) (old : Proof Δ (both N table s log w ctx xs cs)) :
    Proof Δ (both N table s log w h xs cs) :=
  .conjIntro (Control.changeContext eq (.conjLeft old)) (Control.changeContext eq (.conjRight old))

def pairParts (old : Proof Δ (tested N table s log w (joinCode 9 f h) x c)) :
    Proof Δ (.conj (tested N table s log w f (TreeScan.lhs x) (TreeScan.lhs c))
      (tested N table s log w h (TreeScan.rhs x) (TreeScan.rhs c))) := by
  have tree := Proof.conjLeft old
  have kids := Proof.conjRight (Parametric.split tree)
  have guards := Ledger.Seal.TableEdges.split tree (Proof.conjRight old)
  exact .conjIntro (.conjIntro
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft guards))
    (.conjIntro (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))
      (.conjRight guards))

def unpack (Γ : Aux.Ctx)
    (head : Proof Δ (tested N table s log w (formulaAt α υ) (answerAt y) c))
    (old : Proof Δ (both N table s log w (val (Source.Quote.contextP Γ)) xs cs)) :
    Proof Δ (both N table s log (Env.extended false w y)
      (val (Source.Quote.contextP (nextContext α υ Γ)))
      (Control.three (TreeScan.rhs (answerAt y)) xs)
      (Control.three (TreeScan.lhs c) (liftedBook w y xs cs Γ))) := by
  have tree := Proof.conjLeft head
  have body := Proof.conjRight (Proof.conjRight (Parametric.object tree))
  have guard := Ledger.Seal.TableEdges.unpackObject tree (Proof.conjRight head)
  have eq : Proof Δ (.eq (TreeScan.lhs (answerAt y)) y) := ProofTree.leftField 3 _ _
  have moved := Parametric.relabel (mapTwo (extendFrame false) (.refl w) eq)
    (bodyCode α υ) (.refl _) body
  have first := pairParts (.conjIntro moved guard)
  have second := pairParts (Proof.conjRight first)
  exact rewrite (Control.atomsEq α υ Γ) (prepend (.conjLeft first)
    (prepend (.conjLeft second) (prepend (.conjRight second) (liftRows y Γ old))))

end Retention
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
