import TimeTravelZF.BoundaryTablePackingCut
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

def ordinary (old : Proof Δ (onPage k (header g).budget (here k driver g i).log
      (here k driver g i).board table log f x t r w m u l A B c C D))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (armed k driver g i table log f x t r w m u l A B c C D) := by
  have value := Proof.conjLeft old
  have token := Proof.conjLeft value
  have live := Proof.conjRight (Proof.conjRight token)
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft token)
    (.conjIntro (.impElim (.conjLeft live) nz) (.conjRight live))) (.conjRight value)) (.conjRight old)

def restore (old : Proof Δ (onPage k (header g).budget (here k driver g i).log v
      table log f x t r w m u l A B c C D))
    (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v pivot H)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (onPage k (header g).budget dst.log dst.board table log f x t r w m u l A B c C D) := by
  let b := (here k driver g i).board
  have data := Proof.conjRight (.conjRight step)
  have out := Proof.conjRight (.conjRight (.conjRight data))
  have next := TableCopy.preserve (restoreLink k _ _ v b a d pivot J Y)
    (directed k _ v b a d pivot J Y) (Proof.conjLeft old)
  exact .conjIntro (TableCopy.change (Paste.viewEq k (.conjLeft data) out) next)
    (.conjIntro (ChoiceBatch.keepLeft (.conjLeft (.conjRight old)) step) (.conjRight (.conjRight old)))


def resume (outer : Proof Δ (armed k driver g i table log F X T R W M v L I J E P Q))
    (clock : Proof Δ (.eq J (.unary .succ I)))
    (old : Proof Δ (anchored k (header g).budget (here k driver g i).log table log
      (Links.number R) f x t r w m u l A B c C D))
    (done : Proof Δ (delivered k driver g i table F T W M v L I J E P Q)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (onPage k (header g).budget dst.log dst.board table log f x t r w m u l A B c C D) := by
  have addr := Saved.locate outer clock
  have restored := changeBoard (.refl _) addr.symmEq (Proof.conjRight (.conjRight old))
  exact restore restored (.conjLeft (.conjLeft (.conjRight (.conjLeft done))))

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
