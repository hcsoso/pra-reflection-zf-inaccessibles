import TimeTravelZF.BoundaryTableChildSite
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

def childResult (k α υ depth nums : Nat) (Γ : Aux.Ctx) (subtree : Aux.Tree) (driver : Program 3)
    (p i table pc l o log w xs cs ann kids ann₁ kids₁ d m : Term n) :=
  let h := code (n := n) (keySite α υ depth nums Γ subtree)
  let f := formulaAt (n := n) α υ
  let a := Term.numeral (n := n) α
  let b := Term.numeral (n := n) υ
  let ctx := val (n := n) (Source.Quote.contextP Γ)
  let g := SourceBudget.input k p
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let bctx := TreeScan.push atom row
  let fork := TreeScan.push (neg (neg f)) row
  let log₁ := extendedLog k driver g i pc F l log w xs ctx ann kids
  let j := two i
  let deps := branchDeps k driver g i pc f l w ctx xs a b
  let pc₁ := middlePC pc l
  let log₂ := extendedLog k driver g j pc₁ (neg f) o log₁ w deps bctx ann₁ kids₁
  let pc₂ := finalPC pc l o
  let values := finalDeps k driver g i pc f l o w ctx xs a b
  let next := extendedLog k driver g (two j) pc₂ f h log₂ w values fork d m
  let dst := two (two (two (two j)))
  let y := pointAtReturn k driver g i
  let head := certificate α υ w y

  let v := Env.extended false w y
  let target := nextContext α υ Γ
  Formula.conj (located (header g).budget table (.unary .succ pc₂) (here k driver g dst).board
      (Library.Encode.raw (Aux.Replay.lower subtree target) target))
    (.conj (Retention.active k driver g dst table next v (val (Source.Quote.contextP target))
      (Control.three (TreeScan.rhs (answerAt y)) xs)
      (Control.three (TreeScan.lhs head) (Retention.liftedBook w y xs cs Γ)))
      (between k (here k driver g dst).board (pt v (.numeral (α+1))) (pt v .zero) (pt v (.numeral (υ+1)))))

set_option maxHeartbeats 1200000 in
def descendService {ann₁ kids₁ : Term n} (α υ depth nums : Nat) (Γ : Aux.Ctx) (subtree : Aux.Tree)
    (done : Proof Δ (alignedService k α υ Γ driver p i table pc l o
      (code (keySite α υ depth nums Γ subtree)) log w xs cs ann kids ann₁ kids₁ d m)) :
    Proof Δ (childResult k α υ depth nums Γ subtree driver p i table pc l o log w xs cs ann kids ann₁ kids₁ d m) := by
  have site := descendKey α υ depth nums Γ subtree
    (.conjIntro (Proof.conjLeft done) (Proof.conjLeft (Proof.conjRight done)))
  have data := Proof.conjRight (Proof.conjRight done)
  have rows := Retention.rewrite (sourceEqAt α υ Γ).symmEq (Proof.conjLeft data)
  have old := Retention.tail (Retention.tail (Retention.tail rows))
  have answer₀ := Proof.conjRight data
  have newRows := Retention.unpack (α := α) (υ := υ) Γ
    (.conjIntro (Proof.conjLeft answer₀) (Proof.conjLeft (Proof.conjRight answer₀))) old
  exact .conjIntro site (.conjIntro newRows (.conjRight (.conjRight answer₀)))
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
