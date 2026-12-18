import TimeTravelZF.BoundaryHeightsRows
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

namespace Capped
open Travel.Inputs.Archive
open Region
variable {dst : Row n} {P Q : Term n}

def atBoard (k : Nat) (src : Row n) := Heights.state k src.log src.board

def numeral (ok : Proof Δ (Batch.allowed k src x))
    (out : Proof Δ (.eq R (encode (Batch.write k cfg src x i))))
    (old : Proof Δ (atBoard k src)) : Proof Δ (atBoard k (decode R)) :=
  Heights.matched (src := Batch.write k cfg src x i) (decodeEq out)
    (afterDraw cfg.budget i (Batch.chargedLive (Proof.conjRight ok)) (debitState old))

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact Heights.next (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact numeral (.impElim (.conjRight (PRA.under B ok)) choice) eq (PRA.under B old)

def insertState (cfg : Header n) (ok : Proof Δ (Insertion.allowed k src x))
    (old : Proof Δ (atBoard k src)) :
    Proof Δ (atBoard k (Insertion.issue k cfg src x)) := by
  let b := debit src.board
  let a := level k b x
  let N := cfg.budget
  let t := Insertion.base k N src.log b x
  let v := Insertion.firstRoof k N src.log b x a
  have le := Proof.conjRight (Proof.conjRight ok)
  have first := Heights.birth N .zero .zero (.binary (Machine.insertEdges k) b x) (debitState old) le
  have second := Heights.birth N .one .one (.binary (Machine.upperEdges k) t a) first le
  exact Heights.birth N .one .one (.binary (Machine.upperEdges k) v a) second le

def advanceWord (out : Proof Δ (.eq R (Batch.Mixed.update k a v z)))
    (ok : Proof Δ (Batch.Mixed.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact batchStep eq (.impElim (.conjLeft (PRA.under A ok)) choice) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact Heights.matched (src := Insertion.issue k (config a) (decode v) (snd z))
      (decodeEq eq) (insertState _ (.impElim (.conjRight (PRA.under B ok)) choice) (PRA.under B old))

end Capped
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
