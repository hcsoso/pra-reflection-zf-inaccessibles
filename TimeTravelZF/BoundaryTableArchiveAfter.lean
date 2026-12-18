import TimeTravelZF.BoundaryTableArchiveChild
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

namespace ArchiveRows
open Travel (size snoc)
open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage
open Cert.Vault
variable {ledger book dir vault shelf slots zs : Term n}

def sheet (k : Nat) (N p b : Term n) :=
  Prefix.Check.body k (Series.body k N p b .zero 1)

def extendLedger (k : Nat) (N ledger p b : Term n) :=
  snoc ledger (Ledger.entry (sheet k N p b) .zero .zero .zero)

def appendSpecial (k : Nat) (N p b pc w f : Term n)
    (old : Proof Δ (valid log ledger book dir vault shelf)) :
    Proof Δ (valid (nextLog k N log f p b pc w) (extendLedger k N ledger p b)
      book (snoc dir .zero) (snoc vault .zero) (snoc shelf .zero)) := by
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := roof (time k N p b .zero 0) N (indices x)
  let d := roof (time k N p b .zero 1) N (indices z)
  let u := sheet k N p b
  have e := Mixed.freshTarget (Δ := Δ) log f x z x a d u a pc w
  have out := save f x a pc .zero u old (Inputs.initial _ _) (Coverage.empty book (size log))
    (Frozen.initial w) (Inputs.initial _ _)
  exact changeLog (mapTwo Arithmetic.Program.Batch.extend
    (mapTwo .nodeCode e (.refl .zero)) (.refl log)) out

def twiceZero (t : Term n) := snoc (snoc t .zero) .zero

def ledgerAfter (k : Nat) (policy : Program 3) (g i ledger : Term n) :=
  let N := (header g).budget
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let ledger₁ := extendLedger k N ledger first.log (debit first.board)
  extendLedger k N ledger₁ second.log (debit second.board)

def advance (k : Nat) (policy : Program 3) (g i pc w c : Term n) (src : Row n)
    (old : Proof Δ (valid log ledger book dir vault shelf)) :
    Proof Δ (valid (finalLog k policy g i log pc w c src) (ledgerAfter k policy g i ledger)
      book (twiceZero dir) (twiceZero vault) (twiceZero shelf)) := by
  let N := (header g).budget
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let frame := fun tag => triggerFrame tag w (width k src.board) c (size src.log)
  have left := appendSpecial k N first.log (debit first.board) pc (frame 3)
    (Support.Check.Origin.leftHole c) old
  exact appendSpecial k N second.log (debit second.board) pc (frame 4)
    (Support.Check.Origin.rightHole c) left

end ArchiveRows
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
