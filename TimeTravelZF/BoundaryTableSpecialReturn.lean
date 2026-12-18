import TimeTravelZF.BoundaryTableSpecialLabels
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

open Support.Check.Origin (leftHole rightHole)

def later (k : Nat) (N : Term n) (dst : Row n) (v q table log f p b pc w suffix : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  copied k N dst v q table (Travel.snoc (nextLog k N log f p b pc w) suffix) f
    (specialNote k N p b pc w) (specialRef log f) w (Env.obj w)
    (Series.body k N p b .zero 1) .zero (time k N p b .zero 0) (time k N p b .zero 1)
    N (indices x) (indices z)

def bothSaved (k : Nat) (policy : Program 3) (g i p b table log pc f h w y : Term n) :=
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let mid := Batch.Mixed.now k policy g (.unary .succ i)
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 3 i)
  let v := Batch.Mixed.callerPage k N p b
  let q := Batch.Mixed.callerFields k N p b
  let log₁ := nextLog k N log f src.log (debit src.board) pc w
  let note := specialNote k N mid.log (debit mid.board) pc y
  let suffix := Links.target note (specialRef log₁ h)
  Formula.conj (later k N dst v q table log f src.log (debit src.board) pc w suffix)
    (shiftedAt k N dst v q table log₁ h mid.log (debit mid.board) pc y)

set_option maxHeartbeats 2000000 in
def bothCopied (table log pc : Term n)
    (left : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (right : Proof Δ (Batch.Mixed.pairResult k policy g (.unary .succ i)))
    (ret : Proof Δ (Batch.Mixed.returned k policy g (Ordinary.bump 2 i) p b))
    (early : Proof Δ (Env.live (atKey k (header g).budget (Batch.Mixed.now k policy g i)) (Env.obj w)))
    (early₂ : Proof Δ (Env.live (atKey k (header g).budget
      (Batch.Mixed.now k policy g (.unary .succ i))) (Env.obj y)))
    (first : Proof Δ (Internal.lower (header g).budget (.unary .succ (required f))))
    (second : Proof Δ (Internal.lower (header g).budget (.unary .succ (required h)))) :
    Proof Δ (bothSaved k policy g i p b table log pc f h w y) := by
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let mid := Batch.Mixed.now k policy g (.unary .succ i)
  let log₁ := nextLog k N log f src.log (debit src.board) pc w
  let note := specialNote k N mid.log (debit mid.board) pc y
  let suffix := Links.target note (specialRef log₁ h)
  have one := launchPair table log pc left early (withinPrev first)
  have kept := keepDraw one right
  have two := launchPair table log₁ pc right early₂ (withinPrev second)
  exact .conjIntro (through (grow suffix kept) ret first) (through two ret second)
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
