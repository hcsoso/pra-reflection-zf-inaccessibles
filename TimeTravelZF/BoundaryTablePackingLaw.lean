import TimeTravelZF.BoundaryTablePackingRead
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

def oneLaw (k : Nat) (φ : Aux.F) (N p table log ledger book dir vault shelf F a b j X Y U V pc L W v f x d z w m u l A B c C D : Term n) :=
  let ctx := TreeScan.push (Exit.neg f) .zero
  let xs := TreeScan.push x .zero
  let ann := TreeScan.push (Cert.note d) .zero
  let kids := TreeScan.push (Cert.pointer d) .zero
  let y := Mixed.item (size log) F j V pc L W U ctx xs ann kids
  let row := datum (size log) f x (Cert.note d) (Cert.pointer d) w m u l A B c C D
  let slots := TreeScan.push (size book) .zero
  let deps := TreeScan.push d .zero
  let zs := TreeScan.push z .zero
  let out := snoc log y
  let next := snoc ledger (Ledger.entry U ctx xs ann)
  let t := Annotation.encode a b j X Y U V pc L W xs
  let r := reference log F ctx ann kids
  Formula.imp (state k N p table log ledger book dir vault shelf)
    (.imp (Travel.slot p (.unary .succ (Travel.stamp V)) v)
    (.imp (.eq B (.unary .succ A))
    (.imp (onPage k N p v table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D)
    (.imp (.eq (Exit.neg f) (val (Source.Quote.form φ)))
    (.imp (Cert.matchesAt (Exit.neg f) x d)
    (.imp (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z)
      (.conj (state k N p table out next (snoc book row) (snoc dir slots) (snoc vault deps) (snoc shelf zs))
        (.conj (pointsTo out (size out) F t r)
          (child k N p table out next (snoc book row) (snoc dir slots) (snoc vault deps) (snoc shelf zs) t r f)))))))))

set_option maxHeartbeats 700000 in
def oneProof (k : Nat) (φ : Aux.F) (N p table log ledger book dir vault shelf F a b j X Y U V pc L W v f x d z w m u l A B c C D : Term n) :
    Proof Δ (oneLaw k φ N p table log ledger book dir vault shelf F a b j X Y U V pc L W v f x d z w m u l A B c C D) := by
  let ctx := TreeScan.push (Exit.neg f) .zero
  let xs := TreeScan.push x .zero
  let ann := TreeScan.push (Cert.note d) .zero
  let kids := TreeScan.push (Cert.pointer d) .zero
  let y := Mixed.item (size log) F j V pc L W U ctx xs ann kids
  let Ξ : List (Formula n) := (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) ::
    (Cert.matchesAt (Exit.neg f) x d) ::
    (.eq (Exit.neg f) (val (Source.Quote.form φ))) ::
    (onPage k N p v table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) ::
    (.eq B (.unary .succ A)) ::
    (Travel.slot p (.unary .succ (Travel.stamp V)) v) ::
    (state k N p table log ledger book dir vault shelf) :: Δ
  repeat apply Proof.impIntro
  have h0 : Proof Ξ (state k N p table log ledger book dir vault shelf) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have h1 : Proof Ξ (Travel.slot p (.unary .succ (Travel.stamp V)) v) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have h2 : Proof Ξ (.eq B (.unary .succ A)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have h3 : Proof Ξ (onPage k N p v table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) := .logical (.premise (.succ (.succ (.succ .zero))))
  have h4 : Proof Ξ (.eq (Exit.neg f) (val (Source.Quote.form φ))) := .logical (.premise (.succ (.succ .zero)))
  have h5 : Proof Ξ (Cert.matchesAt (Exit.neg f) x d) := .logical (.premise (.succ .zero))
  have h6 : Proof Ξ (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) := .logical (.premise .zero)
  have pos := locate log F j pc L W U ctx xs ann kids h1
  have pack := capture (beginRows y W h0) pos h2 h3 h4 h5 h6
  have result := finishAndRead a b X Y f pack
  exact .conjIntro (.conjLeft result) (.conjIntro (.conjLeft (.conjRight result))
    (.impElim (.conjRight (.conjRight result)) (memHead _ _)))

set_option maxRecDepth 5000 in
def oneInPRA (k : Nat) (φ : Aux.F) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (oneLaw k φ
      (.var 33) (.var 32) (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact oneProof k φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
