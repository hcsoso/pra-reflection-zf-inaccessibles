import TimeTravelZF.BoundaryTableScopeLog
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
variable {src₀ : Row n} {labels : Term n}

def annotated (k : Nat) (policy : Program 3) (g i p b table log pc labels w c : Term n)
    (src : Row n) :=
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let N := (header g).budget
  let updated := labelsAfter labels w c
  Formula.imp (.eq (size labels) (size src.log))
    (.imp (safeLog N labels log)
      (.conj (result k policy g (.unary .succ i) p b table log pc labels w c src)
        (.conj (.eq (size updated) (size dst.log))
          (safeLog N updated (finalLog k policy g i log pc w c src)))))

def annotate (data : Proof Δ (synchronized k policy g i p b table log pc labels w c src₀))
    (ok : Proof Δ (Support.Check.Scope.oneArg (width k src₀.board) (Env.obj w) c)) :
    Proof Δ (annotated k policy g i p b table log pc labels w c src₀) := by
  let A := Formula.eq (size labels) (size src₀.log)
  let B := safeLog (header g).budget labels log
  have still := PRA.under B (Proof.impElim (PRA.under A data) assumeEq)
  have checks := Proof.conjLeft (Proof.conjLeft still)
  exact .impIntro (.impIntro (.conjIntro (.conjLeft still) (.conjIntro (.conjRight still)
    (safeAfter k policy g i pc src₀ (.logical (.premise .zero))
      (PRA.under B (PRA.under A ok)) checks))))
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
