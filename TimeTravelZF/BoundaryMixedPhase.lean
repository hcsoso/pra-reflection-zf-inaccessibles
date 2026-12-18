import TimeTravelZF.BoundaryMixedCall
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

variable {clock : Program 1} {arg rest : Program 3}

def wrap (code : Program 3) :=
  pairCode.apply₂ (.zero 3) (pairCode.apply₂ (.zero 3) code)

def wrapEq (code : Program 3) (i v g : Term n) :
    Proof Δ (.eq (.ternary (wrap code) i v g) (original (.ternary code i v g))) := by
  let ys := triple i v g
  exact binaryComp .pairCode (.zero 3) _ ys (.equation (.zero ys))
    (binaryComp .pairCode (.zero 3) code ys (.equation (.zero ys)) (.refl _))

def pairCodeAt : Program 3 := wrap (doubleCode.apply₂ (.proj 1) (.zero 3))

def pairCodeAtEq (i v g : Term n) :
    Proof Δ (.eq (.ternary pairCodeAt i v g) (original (issuePair (decode v).board .zero))) := by
  let ys := triple i v g
  have eq := (binaryComp doubleCode (.proj 1) (.zero 3) ys
    (.equation (Δ := Δ) (.proj 1 ys)) (.equation (.zero ys))).eqTrans (doubleCodeEq _ _)
  exact (wrapEq _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))

def phase (k : Nat) (clock : Program 1) (arg driver rest : Program 3) :=
  let d := Program.sub.apply₂ (.proj 0 : Program 3) (clock.apply₁ (.proj 2))
  let e := Program.pred.apply₁ d
  let f := Program.pred.apply₁ e
  let h := Program.pred.apply₁ f
  Program.ifZero.apply₃ d (pairCode.apply₂ (constNat 3 1) arg)
    (Program.ifZero.apply₃ e pairCodeAt
      (Program.ifZero.apply₃ f pairCodeAt
        (Program.ifZero.apply₃ h (wrap (compile k driver)) rest)))

def segment (k : Nat) (clock : Program 1) (policy arg driver rest : Program 3) :=
  splice clock policy (phase k clock arg driver rest)

def offsetEq (d : Nat) (i : Term n) :
    Proof Δ (.eq (Ordinary.bump d i) (.binary .add i (.numeral d))) := by
  induction d with
  | zero => exact (addZero i).symmEq
  | succ d ih => exact (mapOne .succ ih).eqTrans (addSucc _ _).symmEq

def phaseEq (d : Nat) (k : Nat) (policy arg driver rest : Program 3) (v : Term n)
    (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let j := Ordinary.bump d i
    Proof Δ (.eq (.ternary (segment k clock policy arg driver rest) j v g)
      (.ternary (phase k clock arg driver rest) j v g)) := by
  let j := Ordinary.bump d i
  let ys := triple j v g
  have left := binaryComp .sub _ (.proj 0) ys
    (unaryComp clock (.proj 2) ys (.equation (Δ := Δ) (.proj 2 ys))) (.equation (.proj 0 ys))
  exact takeZero _ _ _ ys (left.eqTrans
    ((mapTwo .sub atTime (offsetEq d i)).eqTrans (subBound _ _))) (.refl _)

def elapsed (d : Nat) (v : Term n) (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let ys := triple (Ordinary.bump d i) v g
    Proof Δ (.eq (.app (Program.sub.apply₂ (.proj 0) (clock.apply₁ (.proj 2))) ys) (.numeral d)) := by
  let ys := triple (Ordinary.bump d i) v g
  exact (binaryComp .sub (.proj 0) _ ys (.equation (.proj 0 ys))
    (unaryComp clock (.proj 2) ys (.equation (.proj 2 ys)))).eqTrans
      ((mapTwo .sub (offsetEq d i) atTime).eqTrans (cancelFirst _ _))

def phase0 (k : Nat) (policy arg driver rest : Program 3) (v : Term n)
    (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let j := Ordinary.bump 0 i
    Proof Δ (.eq (.ternary (segment k clock policy arg driver rest) j v g) (requestInsert (.ternary arg j v g))) := by
  let ys := triple (Ordinary.bump 0 i) v g
  have d0 := elapsed 0 v atTime
  refine (phaseEq 0 k policy arg driver rest v atTime).eqTrans ?_
  refine takeZero _ _ _ ys d0 ?_
  exact binaryComp .pairCode _ arg ys (numeralEquation ys 1) (.refl _)

def phase1 (k : Nat) (policy arg driver rest : Program 3) (v : Term n)
    (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let j := Ordinary.bump 1 i
    Proof Δ (.eq (.ternary (segment k clock policy arg driver rest) j v g) (original (issuePair (decode v).board .zero))) := by
  let ys := triple (Ordinary.bump 1 i) v g
  have d0 := elapsed 1 v atTime
  have d1 := (unaryComp .pred _ ys d0).eqTrans (predSucc _)
  refine (phaseEq 1 k policy arg driver rest v atTime).eqTrans ?_
  refine takeSucc _ _ _ ys d0 ?_
  refine takeZero _ _ _ ys d1 ?_
  exact pairCodeAtEq _ _ _

def phase2 (k : Nat) (policy arg driver rest : Program 3) (v : Term n)
    (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let j := Ordinary.bump 2 i
    Proof Δ (.eq (.ternary (segment k clock policy arg driver rest) j v g) (original (issuePair (decode v).board .zero))) := by
  let ys := triple (Ordinary.bump 2 i) v g
  have d0 := elapsed 2 v atTime
  have d1 := (unaryComp .pred _ ys d0).eqTrans (predSucc _)
  have d2 := (unaryComp .pred _ ys d1).eqTrans (predSucc _)
  refine (phaseEq 2 k policy arg driver rest v atTime).eqTrans ?_
  refine takeSucc _ _ _ ys d0 ?_
  refine takeSucc _ _ _ ys d1 ?_
  refine takeZero _ _ _ ys d2 ?_
  exact pairCodeAtEq _ _ _

def phase3 (k : Nat) (policy arg driver rest : Program 3) (v : Term n)
    (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let j := Ordinary.bump 3 i
    Proof Δ (.eq (.ternary (segment k clock policy arg driver rest) j v g) (original (.ternary (compile k driver) j v g))) := by
  let ys := triple (Ordinary.bump 3 i) v g
  have d0 := elapsed 3 v atTime
  have d1 := (unaryComp .pred _ ys d0).eqTrans (predSucc _)
  have d2 := (unaryComp .pred _ ys d1).eqTrans (predSucc _)
  have d3 := (unaryComp .pred _ ys d2).eqTrans (predSucc _)
  refine (phaseEq 3 k policy arg driver rest v atTime).eqTrans ?_
  refine takeSucc _ _ _ ys d0 ?_
  refine takeSucc _ _ _ ys d1 ?_
  refine takeSucc _ _ _ ys d2 ?_
  refine takeZero _ _ _ ys d3 ?_
  exact wrapEq _ _ _ _

def phase4 (k : Nat) (policy arg driver rest : Program 3) (v : Term n)
    (atTime : Proof Δ (.eq (.unary clock g) i)) :
    let j := Ordinary.bump 4 i
    Proof Δ (.eq (.ternary (segment k clock policy arg driver rest) j v g) (.ternary rest j v g)) := by
  let ys := triple (Ordinary.bump 4 i) v g
  have d0 := elapsed 4 v atTime
  have d1 := (unaryComp .pred _ ys d0).eqTrans (predSucc _)
  have d2 := (unaryComp .pred _ ys d1).eqTrans (predSucc _)
  have d3 := (unaryComp .pred _ ys d2).eqTrans (predSucc _)
  refine (phaseEq 4 k policy arg driver rest v atTime).eqTrans ?_
  refine takeSucc _ _ _ ys d0 ?_
  refine takeSucc _ _ _ ys d1 ?_
  refine takeSucc _ _ _ ys d2 ?_
  refine takeSucc _ _ _ ys d3 ?_
  exact .refl _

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
