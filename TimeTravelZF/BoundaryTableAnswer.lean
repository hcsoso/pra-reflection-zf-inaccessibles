import TimeTravelZF.BoundaryTableWitness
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

def keyValid (N table s log w y : Term n) :
    let f := tagTerm 3 (.zero : Term n)
    let x := tagTerm 1 (TreeScan.push y .zero)
    Proof Δ (Parametric.valid ByTable.testAt N table s log w f x
      (TreeScan.node (Cert.header f x w .zero) .zero .zero)) :=
  Parametric.make (.conjIntro (ByTable.positive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))

def answerValid (α υ : Nat) (N table log w : Term n) (self : Proof Δ (agrees s y y)) :
    Proof Δ (Parametric.valid ByTable.testAt N table s log w (formulaAt α υ)
      (answerAt y) (certificate α υ w y)) :=
  Parametric.relabel (.refl _) (mapTwo .nodeCode (.refl _) (bodyCode α υ).symmEq) (.refl _)
    (ByTable.packObject .zero .zero self
      (ByTable.combine .zero (orderValid _ _ _ _ _ _ _ _)
        (ByTable.combine .zero (keyValid _ _ _ _ _ y) (orderValid _ _ _ _ _ _ _ _))))

def pointAtReturn (k : Nat) (driver : Program 3) (g i : Term n) :=
  let u := ChoiceBatch.savedAt k driver g (.unary .succ (two (two i))) .zero
  witnessPoint k driver g (two (two (two (two i)))) u

def answer (k α υ : Nat) (driver : Program 3) (g i table log w : Term n) :=
  let y := pointAtReturn k driver g i
  let dst := here k driver g (two (two (two (two (two i)))))
  let s := snapshot k dst.log dst.board
  let tree := certificate α υ w y
  let v := Env.extended false w y
  Formula.conj (Parametric.valid ByTable.testAt (header g).budget table s log w (formulaAt α υ)
      (answerAt y) tree)
    (.conj (Ledger.Physical.ok s tree)
      (between k dst.board (pt v (.numeral (α+1))) (pt v .zero) (pt v (.numeral (υ+1)))))

def certifyAnswer (table log : Term n)
    (data : Proof Δ (obtained k driver g i w (.numeral α) (.numeral υ))) :
    Proof Δ (answer k α υ driver g i table log w) := by
  have facts := Proof.conjRight data
  have edges := Proof.conjRight facts
  exact .conjIntro (answerValid α υ _ table log w (.conjLeft facts))
    (.conjIntro (Control.certify α υ w _ (.conjLeft edges) (.conjRight edges))
      (atChild α υ w (.conjLeft data)))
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
