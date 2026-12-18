import TimeTravelZF.BoundaryMixedSplice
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

namespace Mixed

variable {clock : Program 1} {arg : Program 3}

def start (clock : Program 1) (policy arg : Program 3) :=
  splice clock policy (pairCode.apply₂ (constNat 3 1) arg)

def allowEq (same : Proof Δ (.eq v w))
    (old : Proof Δ (Insertion.allowed k (decode w) x)) :
    Proof Δ (Insertion.allowed k (decode v) x) := by
  let P := Insertion.allowed k (decode (.var 0)) (rise x)
  have inst (y : Term n) : P.instantiate y = Insertion.allowed k (decode y) x := by
    simp only [P,Formula.instantiate,Insertion.allowed,Frame.fuel,controls,decode,debit,charge,
      pointer,parts,companions,chargedBody,Target.body,Target.pair,level,inBoard,width,
      Internal.lower,pair,fst,snd,nonzeroTerm,Formula.neg,Formula.subst,numberSubst,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero,dropRise]
  rw [← inst]
  exact .replace P same.symmEq (by rw [inst]; exact old)

def beginInsert (atTime : Proof Δ (.eq (.unary clock g) i))
    (passed : Proof Δ (Inputs.passes (checkCode k policy) i g))
    (value : Proof Δ (.eq (.ternary arg i (word k policy g i) g) x))
    (ok : Proof Δ (Insertion.allowed k (decode (word k policy g i)) x)) :
    let mixed := start clock policy arg
    let src := now k mixed g i
    Proof Δ (.conj (.eq (reg k mixed g i) (word k policy g i))
      (.conj (Inputs.passes (check k mixed) (.unary .succ i) g)
        (matchesRow (now k mixed g (.unary .succ i)) (Insertion.issue k (header g) src x)))) := by
  let next := pairCode.apply₂ (constNat 3 1) arg
  let mixed := start clock policy arg
  have bound := replaceBound atTime.symmEq (.refl _) (withinSelf i)
  have old := Proof.impElim (.impElim (sameProof k clock policy next g i) bound) passed
  have eq := Proof.conjRight old
  let ys := triple i (reg k mixed g i) g
  have number := (mapThree arg (.refl i) eq (.refl g)).eqTrans value
  have cmd := (switchAt policy next (reg k mixed g i) atTime).eqTrans
    (binaryComp .pairCode _ arg ys (numeralEquation ys 1) number)
  exact .conjIntro eq (insertStep (.conjLeft old) cmd (allowEq eq ok))
end Mixed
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
