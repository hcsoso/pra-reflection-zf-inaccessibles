import TimeTravelZF.BoundaryTablePackingPair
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

def actual (k : Nat) (N P table log ledger book dir vault shelf F pc L W f x d z w m u l A B c C D : Term n)
    (src : Row n) :=
  let b := debit src.board
  let p := src.log
  let v := Series.body k N p b .zero 1
  let a := Series.handle k N p b .zero 0
  let z₁ := Series.handle k N p b .zero 1
  let X := pairPivot k N p b
  let Y := marker k N p b
  let U := Prefix.Check.body k v
  let ctx := TreeScan.push (Exit.neg f) .zero
  let xs := TreeScan.push x .zero
  let ann := TreeScan.push (Cert.note d) .zero
  let kids := TreeScan.push (Cert.pointer d) .zero
  let row := datum (size log) f x (Cert.note d) (Cert.pointer d) w m u l A B c C D
  let slots := TreeScan.push (size book) .zero
  let deps := TreeScan.push d .zero
  let zs := TreeScan.push z .zero
  let t := Annotation.encode a z₁ a X Y U X pc L W xs
  let r := reference log F ctx ann kids
  let out := OrdinaryCall.append log t r
  let next := snoc ledger (Ledger.entry U ctx xs ann)
  Formula.conj (state k N P table out next (snoc book row) (snoc dir slots) (snoc vault deps) (snoc shelf zs))
    (.conj (pointsTo out (size out) F t r)
      (child k N P table out next (snoc book row) (snoc dir slots) (snoc vault deps) (snoc shelf zs) t r f))

set_option maxHeartbeats 900000 in
def registerChild (F pc L : Term n)
    (pages : Proof Δ (.eq P (Series.logAt k N src.log (debit src.board) .zero 2)))
    (fresh : Proof Δ (ChoiceBatch.fresh k N src.log (debit src.board) .zero P V 0))
    (old : Proof Δ (state k N src.log table log ledger book dir vault shelf))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (child : Proof Δ (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D))
    (quoted : Proof Δ (.eq (Exit.neg f) (val (Source.Quote.form φ))))
    (shape : Proof Δ (Cert.matchesAt (Exit.neg f) x d))
    (shadow : Proof Δ (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z)) :
    Proof Δ (actual k N P table log ledger book dir vault shelf F pc L W f x d z w m u l A B c C D src) := by
  let b := debit src.board
  let p := src.log
  let v := Series.body k N p b .zero 1
  let a := Series.handle k N p b .zero 0
  let z₁ := Series.handle k N p b .zero 1
  let X := pairPivot k N p b
  let Y := marker k N p b
  let U := Prefix.Check.body k v
  let ctx := TreeScan.push (Exit.neg f) .zero
  let xs := TreeScan.push x .zero
  let ann := TreeScan.push (Cert.note d) .zero
  let kids := TreeScan.push (Cert.pointer d) .zero
  have law := oneProof (Δ := Δ) k φ N P table log ledger book dir vault shelf F a z₁ a X Y U X
    pc L W v f x d z w m u l A B c C D
  have law := Proof.impElim law (onPair pages old)
  have law := Proof.impElim law (pageOfPair fresh)
  have law := Proof.impElim (Proof.impElim law clock) (freeze (src := src) pages child)
  have packed := Proof.impElim (Proof.impElim (Proof.impElim law quoted) shape) shadow
  have eq := targetEq (Δ := Δ) log F a z₁ a X Y U X pc L W ctx xs ann kids
  have result := changeLog (mapTwo Arithmetic.Program.Batch.extend
    (mapTwo .nodeCode eq (.refl .zero)) (.refl log)) (Proof.conjLeft packed)
  have hit := atEnd (Δ := Δ) log F ctx ann kids (Annotation.encode a z₁ a X Y U X pc L W xs)
  have e := Annotation.head (Annotation.tail (Annotation.tail
    (Proof.refl (Δ := Δ) (reference log F ctx ann kids))))
  have ask := (mapTwo Lists.member e (.refl (Exit.neg f))).eqTrans (memHead _ _)
  exact .conjIntro result (.conjIntro hit (selectChild result hit ask))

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
