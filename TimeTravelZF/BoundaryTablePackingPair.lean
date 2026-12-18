import TimeTravelZF.BoundaryTablePackingLaw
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

open Cert.Vault
variable {φ : Aux.F}

def pairPivot (k : Nat) (N p b : Term n) :=
  roof (time k N p b .zero 0) N (indices (Series.handle k N p b .zero 0))

def marker (k : Nat) (N p b : Term n) :=
  roof (time k N p b .zero 1) N (indices (Series.handle k N p b .zero 1))

def pageOfPair (fresh : Proof Δ (ChoiceBatch.fresh k N p b .zero P V 0)) :
    Proof Δ (Travel.slot P (.unary .succ (Travel.stamp (pairPivot k N p b)))
      (Series.body k N p b .zero 1)) := by
  have stamp : Proof Δ (.eq (Travel.stamp (pairPivot k N p b)) (time k N p b .zero 0)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have clock := (mapOne .succ stamp).eqTrans (Saved.nextTime k N p b .zero 0).symmEq
  exact (mapTwo Lists.lookup (.refl P) clock).eqTrans (ChoiceBatch.unpack fresh).past

def freeze (pages : Proof Δ (.eq P (Series.logAt k N src.log (debit src.board) .zero 2)))
    (old : Proof Δ (onPage k N src.log src.board table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N P (Series.body k N src.log (debit src.board) .zero 1)
      table log f x t r w m u l A B c C D) := by
  let b := debit src.board
  let page := Series.body k N src.log b .zero 1
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight old))
  have saved : Proof Δ (onPage k N (Series.logAt k N src.log b .zero 1) page
      table log f x t r w m u l A B c C D) :=
    .conjIntro (TableCopy.series .zero 1 (TableCopy.pay (.conjLeft old)))
      (.conjIntro (link.pay.series .zero 1).give (.conjRight (.conjRight old)))
  exact changeBoard pages (.refl _) (appendPage page saved)

def onPair (pages : Proof Δ (.eq P (Series.logAt k N p b .zero 2)))
    (old : Proof Δ (state k N p table log ledger book dir vault shelf)) :
    Proof Δ (state k N P table log ledger book dir vault shelf) :=
  .conjIntro (rebase pages (extendArchive _ (extendArchive _ (.conjLeft old)))) (.conjRight old)

def changeLog (eq : Proof Δ (.eq s log))
    (old : Proof Δ (state k N p table log ledger book dir vault shelf)) :
    Proof Δ (state k N p table s ledger book dir vault shelf) := by
  have cfg := mapTwo .pairCode (.refl (pair N p)) (mapTwo .pairCode (.refl table) eq)
  exact .conjIntro ((mapTwo (Inputs.check (Entries.step (PhysicalBook.test k))) (.refl (size book))
    (mapTwo .pairCode (.refl book) cfg)).eqTrans (.conjLeft old))
    (ArchiveRows.changeLog eq (.conjRight old))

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
