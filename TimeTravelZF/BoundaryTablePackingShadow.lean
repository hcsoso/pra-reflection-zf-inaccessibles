import TimeTravelZF.BoundaryTablePackingRows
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

def collecting (k : Nat) (N p table log y ledger book dir vault shelf W ctx xs ann kids slots deps zs : Term n) :=
  Formula.conj (building k N p table log y ledger book dir vault shelf ctx xs ann kids slots)
    (.conj (Frozen.live W ctx ann kids) (Frozen.Shadow.covers W ctx deps zs))

def beginRows (y W : Term n) (old : Proof Δ (state k N p table log ledger book dir vault shelf)) :
    Proof Δ (collecting k N p table log y ledger book dir vault shelf W
      .zero .zero .zero .zero .zero .zero .zero) :=
  .conjIntro (start y old) (.conjIntro (Frozen.initial _) (Inputs.initial _ _))

def capture (old : Proof Δ (collecting k N p table log y ledger book dir vault shelf W
      ctx xs ann kids slots deps zs))
    (slot : Proof Δ (position p log y v))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (child : Proof Δ (onPage k N p v table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D))
    (quoted : Proof Δ (.eq (Exit.neg f) (val (Source.Quote.form φ))))
    (shape : Proof Δ (Cert.matchesAt (Exit.neg f) x d))
    (shadow : Proof Δ (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z)) :
    let row := datum (size log) f x (Cert.note d) (Cert.pointer d) w m u l A B c C D
    Proof Δ (collecting k N p table log y ledger (snoc book row) dir vault shelf W
      (TreeScan.push (Exit.neg f) ctx) (TreeScan.push x xs) (TreeScan.push (Cert.note d) ann)
      (TreeScan.push (Cert.pointer d) kids) (TreeScan.push (size book) slots)
      (TreeScan.push d deps) (TreeScan.push z zs)) :=
  .conjIntro (negative (.conjLeft old) slot clock child)
    (.conjIntro (Frozen.Shadow.insert (.conjLeft (.conjRight old)) quoted shape shadow)
      (Frozen.Shadow.add (.conjRight (.conjRight old)) shadow))

def skip (old : Proof Δ (collecting k N p table log y ledger book dir vault shelf W
      ctx xs ann kids slots deps zs))
    (ne : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg)
    (quoted : Proof Δ (.eq f (val (Source.Quote.form φ))))
    (shape : Proof Δ (Cert.matchesAt f x d))
    (shadow : Proof Δ (Frozen.Shadow.valid (Library.Partial.Walk.code W f) d z)) :
    Proof Δ (collecting k N p table log y ledger book dir vault shelf W
      (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push (Cert.note d) ann)
      (TreeScan.push (Cert.pointer d) kids) (TreeScan.push .zero slots)
      (TreeScan.push d deps) (TreeScan.push z zs)) :=
  .conjIntro (positive _ _ _ _ (.conjLeft old) ne)
    (.conjIntro (Frozen.Shadow.insert (.conjLeft (.conjRight old)) quoted shape shadow)
      (Frozen.Shadow.add (.conjRight (.conjRight old)) shadow))

def commitRows (old : Proof Δ (collecting k N p table log
      (Mixed.item (size log) f j v pc l w u ctx xs ann kids) ledger book dir vault shelf w
        ctx xs ann kids slots deps zs)) :
    Proof Δ (state k N p table
      (snoc log (Mixed.item (size log) f j v pc l w u ctx xs ann kids))
      (snoc ledger (Ledger.entry u ctx xs ann)) book (snoc dir slots)
      (snoc vault deps) (snoc shelf zs)) :=
  finish (.conjLeft old) (.conjLeft (.conjRight old)) (.conjRight (.conjRight old))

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
