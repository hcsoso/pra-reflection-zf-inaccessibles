import TimeTravelZF.BoundaryTablePhysicalCheck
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

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

def triple (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (old : Proof Δ (checked k N src₀.log table log book)) :
    Proof Δ (checked k N dst₀.log table log book) :=
  rebase (.conjLeft step) (extendArchive _ (extendArchive _ (extendArchive _ old)))

def pairStep (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (checked k N (Batch.Mixed.now k policy g i).log table log book)) :
    Proof Δ (checked k N (Batch.Mixed.now k policy g (.unary .succ i)).log table log book) :=
  rebase (.conjLeft (.conjRight (.conjRight step))) (extendArchive _ (extendArchive _ old))

def after (pc w c : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ x)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (old : Proof Δ (checked k (header g).budget src₀.log table log book)) :
    Proof Δ (checked k (header g).budget (Batch.Mixed.now k policy g (Ordinary.bump 4 i)).log
      table (finalLog k policy g i log pc w c src₀) book) := by
  have first := pairStep (Proof.conjLeft post) (triple step old)
  have second := pairStep (Proof.conjLeft (Proof.conjRight post)) first
  have back := Proof.conjRight (Proof.conjRight post)
  exact extendLog _ (extendLog _ (rebase (.conjLeft (.conjRight (.conjRight back))) second))

end PhysicalBook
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
