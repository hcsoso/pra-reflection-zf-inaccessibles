import TimeTravelZF.BoundaryLaunchReduction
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

variable {fuel : Program 1}

def testAt (k : Nat) (policy : Program 3) (fuel : Program 1) (p i : Term n) :=
  Formula.imp (.eq (.unary (Theory.refute k) p) .one)
    (Inputs.passes (checkCode k policy) i (.unary (parameter k fuel) p))

def commandSentence (k : Nat) (policy : Program 3) (fuel : Program 1) : Formula 0 :=
  .all (.all (testAt k policy fuel (.var 1) (.var 0)))

theorem testFree (k : Nat) (policy : Program 3) (fuel : Program 1) (p i : Term n) :
    QuantifierFree (testAt k policy fuel p i) := .imp (.eq _ _) (.eq _ _)

def certify (run : Prefixes k policy fuel) : Proof [] (commandSentence k policy fuel) := by
  refine .allIntro (.allIntro (.impIntro ?_))
  let p : Term 2 := .var 1
  let i : Term 2 := .var 0
  let Γ := [Formula.eq (.unary (Theory.refute k) p) .one]
  have src := Theory.Compile.refutationValid (Δ := Γ) (p := p) k assumeEq
  exact (mapTwo (Inputs.check (checkCode k policy)) (.refl i)
    (parameterEq k fuel p)).eqTrans (run p i src)

private theorem casesPos {k : Nat} {α : Type} {a : α} {next : Fin k → α} {i : Fin (k+1)}
    (h : i ≠ 0) : Fin.cases a next i = next (i.pred h) := by
  refine Fin.cases (fun hx => False.elim (hx rfl)) ?_ i h
  intro j hj
  rfl

def framesInPRA (k : Nat) (policy : Program 3) (fuel : Program 1) :
    Proof [] (.imp (commandSentence k policy fuel) (reduction k policy fuel).allFrames) := by
  refine .impIntro (.allIntro (.allIntro ?_))
  let Γ := [(commandSentence k policy fuel).weaken.weaken]
  have hs : Proof Γ (commandSentence k policy fuel).weaken.weaken := .logical (.premise .zero)
  have hp : Proof Γ (.all (testAt k policy fuel (.var 2) (.var 0))) := by
    simpa (disch := decide) [casesPos,commandSentence,testAt,Inputs.passes,Inputs.bad,
      Formula.weaken,Formula.instantiate,Formula.rename,Formula.subst,Term.rename,Term.subst,
      Fin.cases_zero,Fin.cases_succ] using Proof.allElim (.var 1) hs
  have hi : Proof Γ (testAt k policy fuel (.var 1) (.var 0)) := by
    simpa (disch := decide) [casesPos,testAt,Inputs.passes,Inputs.bad,
      Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,Fin.cases_succ] using
      Proof.allElim (.var 0) hp
  let p : Term 2 := .var 1
  let i : Term 2 := .var 0
  let P := Formula.eq (.unary (Theory.refute k) p) .one
  have ok := Proof.impElim (PRA.under P hi) assumeEq
  have steps := (mapTwo (Inputs.check (checkCode k policy)) (.refl i)
    (parameterEq k fuel p).symmEq).eqTrans ok
  exact .impIntro (.conjIntro (passed steps) (legal steps))

def reductionInPRA (k : Nat) (policy : Program 3) (fuel : Program 1) :
    Proof [] (.imp (stop (game k) (reduction k policy fuel).schedule)
      (.imp (commandSentence k policy fuel) (Theory.consistency k))) := by
  let d := reduction k policy fuel
  let S := stop (game k) d.schedule
  let C := commandSentence k policy fuel
  have ok : Proof [C,S] d.allFrames := .impElim
    (PRA.under C (PRA.under S (framesInPRA k policy fuel))) (.logical (.premise .zero))
  exact .impIntro (.impIntro (.impElim (.impElim (PRA.under C (PRA.under S d.eliminate))
    (.logical (.premise (.succ .zero)))) ok))

def conditional (k : Nat) (policy : Program 3) (fuel : Program 1) :
    WithStop (game k) (.imp (commandSentence k policy fuel) (Theory.consistency k)) :=
  .mp (.pra (reductionInPRA k policy fuel)) (.instanceFor _)

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
