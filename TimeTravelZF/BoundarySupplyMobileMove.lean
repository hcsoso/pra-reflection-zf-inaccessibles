import TimeTravelZF.BoundarySupplyMobileMap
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

def moveRow (old : Proof Δ (Entries.valid (test k driver)
      (Dependencies.context (pair g bound) i table log) z))
    (done : Proof Δ (delivered k driver g i table F T W M v L I J E P Q))
    (le : Proof Δ (Internal.lower (Denials.rank F) bound)) :
    let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
    Proof Δ (Entries.valid (test k driver)
      (Dependencies.context (pair g bound) (.unary .succ i) table log) (copied k z v q)) := by
  have e := unpair (Δ := Δ) z
  have data := decode ((mapTwo (test k driver) e (.refl _)).eqTrans old)
  have rank := Proof.conjLeft data
  have call := Proof.conjRight data
  have next := Copy.nest (.conjRight call) done (extendBound le rank)
  exact encode (.conjIntro rank (.conjIntro (.conjLeft call) (.conjLeft next)))

def move (old : Proof Δ (live k driver g i table log bound pool))
    (done : Proof Δ (delivered k driver g i table F T W M v L I J E P Q))
    (le : Proof Δ (Internal.lower (Denials.rank F) bound)) :
    let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
    Proof Δ (live k driver g (.unary .succ i) table log bound (image k pool v q)) := by
  let q := ChoiceBatch.pasteData (header g).budget (markDot T) (Annotation.origin T) L I J E P Q
  let dst := image k pool v q
  let ctx := Dependencies.context (pair g bound) (.unary .succ i) table log
  let idx := Inputs.witness (Entries.step (test k driver)) (size dst) (pair dst ctx)
  let U := Inputs.inRange dst idx
  refine Entries.build (.impIntro ?_)
  have lt : Proof (U :: Δ) (Inputs.inRange pool idx) :=
    replaceBound (View.mappedSize (shift k) pool (pair v q)) (.refl _) assumeEq
  have hit := Inputs.available lt
  have eq := Inputs.value (atSlot k v q hit)
  have carried := moveRow (Entries.get (PRA.under _ old) hit) (PRA.under _ done) (PRA.under _ le)
  exact (mapTwo (test k driver) eq (.refl ctx)).eqTrans carried

end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
