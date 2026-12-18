import TimeTravelZF.BoundaryTablePackingPosition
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

namespace Packing
open Travel (snoc)
variable {slots zs : Term n}

/-- The parent row is fixed while the directory is assembled. Its children
are checked on its saved page. The history only grows at sealing time. -/
def building (k : Nat) (N p table log y ledger book dir vault shelf ctx xs ann kids slots : Term n) :=
  Formula.conj (checked k N p table (snoc log y) book)
    (.conj (ArchiveRows.valid log ledger book dir vault shelf)
      (.conj (availableNow log ctx ann kids)
        (Coverage.covers book (size log) ctx xs ann kids slots)))

def start (y : Term n) (old : Proof Δ (state k N p table log ledger book dir vault shelf)) :
    Proof Δ (building k N p table log y ledger book dir vault shelf .zero .zero .zero .zero .zero) :=
  .conjIntro (extendLog y (.conjLeft old)) (.conjIntro (.conjRight old)
    (.conjIntro (Inputs.initial _ _) (Coverage.empty _ _)))

def negative (old : Proof Δ (building k N p table log y ledger book dir vault shelf ctx xs ann kids slots))
    (slot : Proof Δ (position p log y v))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (child : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    let z := datum (size log) f x t r w m u l A B c C D
    Proof Δ (building k N p table log y ledger (snoc book z) dir vault shelf
      (TreeScan.push (Exit.neg f) ctx) (TreeScan.push x xs) (TreeScan.push t ann)
      (TreeScan.push r kids) (TreeScan.push (size book) slots)) := by
  have tail := Proof.conjRight old
  have info := Proof.conjRight tail
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft child))
  exact .conjIntro (add (.conjLeft old) (install slot clock child))
    (.conjIntro (ArchiveRows.addCertificate _ (.conjLeft tail))
      (.conjIntro (link (.conjLeft info) hit)
        (Coverage.add f x t r w m u l A B c C D (.conjRight info))))

def positive (x t r a : Term n)
    (old : Proof Δ (building k N p table log y ledger book dir vault shelf ctx xs ann kids slots))
    (ne : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg) :
    Proof Δ (building k N p table log y ledger book dir vault shelf
      (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push t ann)
      (TreeScan.push r kids) (TreeScan.push a slots)) := by
  have tail := Proof.conjRight old
  have info := Proof.conjRight tail
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft tail)
    (.conjIntro (Inputs.extend (.conjLeft info)
      (Links.encode (.impIntro (.absurd (.impElim (PRA.under _ ne) assumeEq)))))
      (Coverage.positive _ _ _ _ ne (.conjRight info))))

def finish (old : Proof Δ (building k N p table log
      (Mixed.item (size log) f j v pc l w u ctx xs ann kids) ledger book dir vault shelf ctx xs ann kids slots))
    (nums : Proof Δ (Cert.Vault.Frozen.live w ctx ann kids))
    (marks : Proof Δ (Cert.Vault.Frozen.Shadow.covers w ctx deps zs)) :
    Proof Δ (state k N p table
      (snoc log (Mixed.item (size log) f j v pc l w u ctx xs ann kids))
      (snoc ledger (Ledger.entry u ctx xs ann)) book (snoc dir slots)
      (snoc vault deps) (snoc shelf zs)) := by
  have tail := Proof.conjRight old
  have info := Proof.conjRight tail
  exact .conjIntro (.conjLeft old) (ArchiveRows.save _ _ _ _ _ _
    (.conjLeft tail) (.conjLeft info) (.conjRight info) nums marks)

end Packing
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
