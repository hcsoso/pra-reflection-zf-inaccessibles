import TimeTravelZF.BoundaryTableCopyClock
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

open Travel (size)
variable {src₀ : Row n}

def synchronized (k : Nat) (policy : Program 3) (g i p b table log pc labels w c : Term n)
    (src : Row n) :=
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  Formula.imp (.eq (size labels) (size src.log))
    (.conj (result k policy g (.unary .succ i) p b table log pc labels w c src)
      (.eq (size (labelsAfter labels w c)) (size dst.log)))

def syncAfter (table log pc labels : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ x)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (bounds : Proof Δ (.conj (Env.live (width k src₀.board) (Env.obj w))
      (prices (header g).budget c))) :
    Proof Δ (synchronized k policy g i p b table log pc labels w c src₀) := by
  let sync := Formula.eq (size labels) (size src₀.log)
  have e : Proof (sync :: Δ) sync := assumeEq
  have lift (d : Nat) : Proof (sync :: Δ)
      (.eq (Ordinary.bump d (size labels)) (Ordinary.bump d (size src₀.log))) := by
    induction d with
    | zero => exact e
    | succ d ih => exact mapOne .succ ih
  have proof := fromPost table log pc labels step post bounds
  exact .impIntro (.conjIntro (.impElim (PRA.under sync proof) e)
    ((clocks labels w c).eqTrans ((lift 7).eqTrans (PRA.under sync (postClock step post).symmEq))))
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
