import TimeTravelZF.BoundarySupplyCoveredReturn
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

def transportArray {col : Column} {j' ctx' xs' : Term n}
    (ej : Proof Δ (.eq j' j)) (ec : Proof Δ (.eq ctx' ctx)) (ex : Proof Δ (.eq xs' xs))
    (old : Proof Δ (Inputs.aligned (test col) (pair book j) ctx xs slots)) :
    Proof Δ (Inputs.aligned (test col) (pair book j') ctx' xs' slots) := by
  have len := mapOne Lists.size ec
  have eq := mapTwo .pairCode (mapTwo .pairCode (.refl book) ej)
    (mapTwo .pairCode ec (mapTwo .pairCode ex (.refl slots)))
  exact .conjIntro ((mapOne Lists.size ex).eqTrans ((Proof.conjLeft old).eqTrans len.symmEq))
    (.conjIntro ((Proof.conjLeft (.conjRight old)).eqTrans len.symmEq)
      ((mapTwo (Inputs.check (Inputs.inspect (test col))) len eq).eqTrans
        (.conjRight (.conjRight old))))

def sealContext (F : Term n) (e : Proof Δ (.eq (Annotation.deps T) deps))
    (old : Proof Δ (covers book (size log) ctx deps ann kids slots)) :
    Proof Δ (complete book T (reference log F ctx ann kids) slots) := by
  have eq := Proof.refl (Δ := Δ) (reference log F ctx ann kids)
  have num := Annotation.head eq
  have rest := Annotation.tail (Annotation.tail eq)
  have head := Annotation.head rest
  have data := Annotation.tail rest
  exact .conjIntro (transportArray num head e (.conjLeft old))
    (.conjIntro (transportArray num head (Annotation.head data) (.conjLeft (.conjRight old)))
      (transportArray num head (Annotation.tail data) (.conjRight (.conjRight old))))

def save (F f x t r w m u l A B c C D : Term n)
    (e : Proof Δ (.eq (Annotation.deps T) (TreeScan.push x deps)))
    (old : Proof Δ (covers book (size log) ctx deps ann kids slots)) :
    let ref := headRef log F f ctx ann kids t r
    let next := Travel.snoc book (datum (Links.number ref) f x t r w m u l A B c C D)
    Proof Δ (complete next T ref (TreeScan.push (size book) slots)) := by
  let ref := headRef log F f ctx ann kids t r
  let row := datum (Links.number ref) f x t r w m u l A B c C D
  have num : Proof Δ (.eq (Links.number ref) (size log)) := pairFields.left _ _
  have eq : Proof Δ (.eq row (datum (size log) f x t r w m u l A B c C D)) :=
    mapTwo .pairCode (mapTwo .pairCode (mapTwo .pairCode num (.refl _)) (.refl _)) (.refl _)
  exact sealContext F e (insert (grow row old)
    ((Travel.Birth.last book row).eqTrans (mapOne .succ eq)))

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
