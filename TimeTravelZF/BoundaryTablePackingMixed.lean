import TimeTravelZF.BoundaryTablePackingActual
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

def mixedLaw (k : Nat) (policy : Program 3) (φ : Aux.F) (g i table log ledger book dir vault shelf F pc L W f x d z w m u l A B c C D : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  Formula.imp (Inputs.passes (Batch.Mixed.check k policy) i g)
    (.imp (Batch.Mixed.active k policy g i)
    (.imp (Batch.Mixed.atPair k policy g i)
    (.imp (nonzeroTerm (Frame.fuel src.board))
    (.imp (state k N src.log table log ledger book dir vault shelf)
    (.imp (.eq B (.unary .succ A))
    (.imp (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D)
    (.imp (.eq (Exit.neg f) (val (Source.Quote.form φ)))
    (.imp (Cert.matchesAt (Exit.neg f) x d)
    (.imp (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z)
      (.conj (Batch.Mixed.pairResult k policy g i)
        (actual k N (Batch.Mixed.now k policy g (.unary .succ i)).log table log ledger book dir vault shelf
          F pc L W f x d z w m u l A B c C D src)))))))))))

set_option maxHeartbeats 900000 in
def mixedProof (k : Nat) (policy : Program 3) (φ : Aux.F) (g i table log ledger book dir vault shelf F pc L W f x d z w m u l A B c C D : Term n) :
    Proof Δ (mixedLaw k policy φ g i table log ledger book dir vault shelf F pc L W f x d z w m u l A B c C D) := by
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let Ξ : List (Formula n) := (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) ::
    (Cert.matchesAt (Exit.neg f) x d) ::
    (.eq (Exit.neg f) (val (Source.Quote.form φ))) ::
    (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) ::
    (.eq B (.unary .succ A)) ::
    (state k N src.log table log ledger book dir vault shelf) ::
    (nonzeroTerm (Frame.fuel src.board)) ::
    (Batch.Mixed.atPair k policy g i) ::
    (Batch.Mixed.active k policy g i) ::
    (Inputs.passes (Batch.Mixed.check k policy) i g) :: Δ
  repeat apply Proof.impIntro
  have h0 : Proof Ξ (Inputs.passes (Batch.Mixed.check k policy) i g) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have h1 : Proof Ξ (Batch.Mixed.active k policy g i) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have h2 : Proof Ξ (Batch.Mixed.atPair k policy g i) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have h3 : Proof Ξ (nonzeroTerm (Frame.fuel src.board)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have h4 : Proof Ξ (state k N src.log table log ledger book dir vault shelf) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have h5 : Proof Ξ (.eq B (.unary .succ A)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have h6 : Proof Ξ (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) := .logical (.premise (.succ (.succ (.succ .zero))))
  have h7 : Proof Ξ (.eq (Exit.neg f) (val (Source.Quote.form φ))) := .logical (.premise (.succ (.succ .zero)))
  have h8 : Proof Ξ (Cert.matchesAt (Exit.neg f) x d) := .logical (.premise (.succ .zero))
  have h9 : Proof Ξ (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) := .logical (.premise .zero)
  have run := Batch.Mixed.pairRun h0 h1 h2 h3
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight run))
  exact .conjIntro run (registerChild (src := src) F pc L pages (Batch.Mixed.newPair run) h4 h5 h6 h7 h8 h9)

set_option maxRecDepth 5000 in
def mixedInPRA (k : Nat) (policy : Program 3) (φ : Aux.F) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (mixedLaw k policy φ
      (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact mixedProof k policy φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
