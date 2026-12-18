import TimeTravelZF.BoundaryTableCopyPost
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
variable {src₀ dst₀ : Row n}

def clocks (labels w c : Term n) :
    Proof Δ (.eq (size (labelsAfter labels w c)) (Ordinary.bump 7 (size labels))) := by
  let first := Travel.snoc labels (Support.Check.Origin.label c (Env.obj w))
  have grow (d : Nat) : Proof Δ (.eq (size (padLabels first d))
      (Ordinary.bump d (.unary .succ (size labels)))) := by
    induction d with
    | zero => exact Travel.Birth.length _ _
    | succ d ih => exact (Travel.Birth.length _ _).eqTrans (mapOne .succ ih)
  exact grow 6

def tripleClock (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x))) :
    Proof Δ (.eq (size dst₀.log) (Ordinary.bump 3 (size src₀.log))) := by
  let N := cfg.budget
  let b := debit src₀.board
  let a := level k b x
  let p := src₀.log
  have e := Target.appendSize (Δ := Δ) p b
  have f := (Target.appendSize (History.Insertion.firstLog p b)
    (History.Insertion.base k N p b x)).eqTrans (mapOne .succ e)
  have h := (Target.appendSize (History.Insertion.secondLog k N p b x)
    (History.Insertion.firstRoof k N p b x a)).eqTrans (mapOne .succ f)
  exact (mapOne Lists.size (.conjLeft step)).eqTrans h

def doubleClock (step : Proof Δ (Batch.Mixed.pairResult k policy g i)) :
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (.eq (size dst.log) (Ordinary.bump 2 (size src.log))) := by
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let b := debit src.board
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have e := Target.appendSize (Δ := Δ) src.log b
  have f := (Target.appendSize (Series.logAt k N src.log b .zero 1)
    (Series.body k N src.log b .zero 1)).eqTrans (mapOne .succ e)
  exact (mapOne Lists.size eq).eqTrans f

def postClock (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ x)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b)) :
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (.eq (size dst.log) (Ordinary.bump 7 (size src₀.log))) := by
  have first := tripleClock step
  have second := (doubleClock (.conjLeft post)).eqTrans (mapOne .succ (mapOne .succ first))
  have last := Proof.conjRight post
  have third := (doubleClock (.conjLeft last)).eqTrans (mapOne .succ (mapOne .succ second))
  have ret := Proof.conjRight last
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight ret))
  exact (mapOne Lists.size eq).eqTrans third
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
