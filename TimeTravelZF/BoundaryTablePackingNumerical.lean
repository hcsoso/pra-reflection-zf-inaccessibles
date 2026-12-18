import TimeTravelZF.BoundaryTablePackingProjection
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

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

namespace Resume
open Track.Batch (packet)
variable {T Y Z : Term n}

open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (callAtWidth computedCall cutGrade)
open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue (cons event driverCode pop emit)
variable {init : Program 1} {advance rest : Program 3}

open Cert.Vault
open Annotation (consEq)

def leafShadow (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D))
    (same : Proof Δ (Correspondence.agreement W w f f)) :
    Proof Δ (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f))
      (leafData f x t r) (Frozen.Shadow.cutLabel W f)) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have src := Proof.conjLeft data
  have fr := Proof.conjLeft (Proof.conjRight data)
  have link := same.eqTrans (Frozen.codeEq (w := w) (v := Annotation.frame t)
    (mapOne .rightCode (mapOne bindings fr.symmEq)) src.symmEq)
  exact Frozen.Shadow.change (Dynamic.negative true f (Env.nums W)).symmEq (Frozen.Shadow.deny _ _ _ _ _ link)

end Resume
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
