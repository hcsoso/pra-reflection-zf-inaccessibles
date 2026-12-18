import TimeTravelZF.BoundaryMixedDispatch
import TimeTravelZF.ReverseStep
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

variable {clock : Program 1} {next : Program 3}

def splice (clock : Program 1) (policy next : Program 3) : Program 3 :=
  let remaining := Program.sub.apply₂ (clock.apply₁ (.proj 2)) (.proj 0 : Program 3)
  let prior := pairCode.apply₂ (.zero 3) (pairCode.apply₂ (.zero 3) policy)
  Program.ifZero.apply₃ remaining next prior

def earlier (next : Program 3) (bound : Proof Δ (Internal.lower (.unary clock g) (.unary .succ i)))
    (eq : Proof Δ (.eq v (word k policy g i))) :
    Proof Δ (.eq (.ternary (splice clock policy next) i v g) (original (choiceAt k policy g i))) := by
  let ys := triple i v g
  have left := binaryComp .sub _ (.proj 0) ys
    (unaryComp clock (.proj 2) ys (.equation (Δ := Δ) (.proj 2 ys))) (.equation (.proj 0 ys))
  have cmd := mapThree policy (Proof.refl i) eq (Proof.refl g)
  exact takeSucc _ _ _ ys (left.eqTrans (Aux.Replay.Numeric.Internal.Script.gapNext bound))
    (binaryComp .pairCode (.zero 3) _ ys (.equation (.zero ys))
      (binaryComp .pairCode (.zero 3) policy ys (.equation (.zero ys)) cmd))

def switchAt (policy next : Program 3) (v : Term n) (eq : Proof Δ (.eq (.unary clock g) i)) :
    Proof Δ (.eq (.ternary (splice clock policy next) i v g) (.ternary next i v g)) := by
  let ys := triple i v g
  have left := binaryComp .sub _ (.proj 0) ys
    (unaryComp clock (.proj 2) ys (.equation (Δ := Δ) (.proj 2 ys))) (.equation (.proj 0 ys))
  exact takeZero _ _ _ ys (left.eqTrans ((mapTwo .sub eq (.refl _)).eqTrans (diffSelf i))) (.refl _)

def sameRun (k : Nat) (clock : Program 1) (policy next : Program 3) (g i : Term n) :=
  let mixed := splice clock policy next
  Formula.imp (Internal.lower (.unary clock g) i)
    (.imp (Inputs.passes (checkCode k policy) i g)
      (.conj (Inputs.passes (check k mixed) i g) (.eq (reg k mixed g i) (word k policy g i))))

def sameStep (ih : Proof Δ (sameRun k clock policy next g i)) :
    Proof Δ (sameRun k clock policy next g (.unary .succ i)) := by
  let A := Internal.lower (.unary clock g) (.unary .succ i)
  let B := Inputs.passes (checkCode k policy) (.unary .succ i) g
  let mixed := splice clock policy next
  have bound : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have tests : Proof (B :: A :: Δ) B := assumeEq
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) (withinPrev bound))
    (Inputs.previous tests)
  have eq := Proof.conjRight old
  have cmd := earlier next bound eq
  have ok := originalOK eq cmd (readGuard (Inputs.lastTest tests))
  have step := (succEq k mixed g i).eqTrans ((originalEq eq cmd k (fst g)).eqTrans
    (nextEq k policy g i).symmEq)
  exact .impIntro (.impIntro (.conjIntro
    ((Inputs.yes (give (policy := mixed) (i := i) (g := g) ok)).eqTrans (.conjLeft old)) step))

theorem sameSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (clock : Program 1)
    (policy next : Program 3) (g i : Term n) :
    (sameRun k clock policy next g i).subst σ =
      sameRun k clock policy next (g.subst σ) (i.subst σ) := by
  simp only [sameRun,Internal.lower,Inputs.passes,Inputs.bad,reg,word,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]

def sameProof (k : Nat) (clock : Program 1) (policy next : Program 3) (g i : Term n) :
    Proof Δ (sameRun k clock policy next g i) := by
  let A := sameRun k clock policy next (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,sameSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.conjIntro (Inputs.empty _ _)
        ((startEq _ _ _).eqTrans (zeroEq _ _ _).symmEq)))
    · simp only [A,atSuccessor,sameSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (sameStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,sameSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all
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
