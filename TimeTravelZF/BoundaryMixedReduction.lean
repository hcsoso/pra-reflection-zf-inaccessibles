import TimeTravelZF.BoundaryMixedSchedule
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

def atRoot (steps : Proof Δ (Inputs.passes (check k policy) i (root k c a))) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) (amount i)) := by
  have ok := reached steps
  have ready := Proof.conjLeft (Proof.conjLeft ok)
  exact (mapTwo (game k).legal (readRoot _ _ _).budget.symmEq (.conjRight ok)).eqTrans
    (Permanent.legal (.conjLeft ready))

def atZero (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) .zero) :=
  (mapTwo (game k).legal (.refl _) (historyBase _ _ _ _)).eqTrans
    (Permanent.legal (Deduction.empty (Machine.init k) (moves k) (amount c)))

def atOne (k : Nat) (policy : Program 3) (c a : Term n) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) (.unary .succ .zero)) :=
  (mapTwo (game k).legal (.refl _) (firstEq _ _ _ _)).eqTrans
    (Permanent.legal (BankSeed.result k (amount c)))

def castTime (e : Proof Δ (.eq j i))
    (h : Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) i)) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) j) :=
  (mapTwo (game k).legal (.refl _) (mapThree (Stopping.history (game k).snoc (schedule k policy))
    e (.refl _) (.refl _))).eqTrans h

def reduceSteps (e : Proof Δ (.eq i (.unary .succ j)))
    (h : Proof Δ (Inputs.passes (check k policy) i g)) :
    Proof Δ (Inputs.passes (check k policy) j g) :=
  Inputs.previous ((mapTwo (Inputs.check (check k policy)) e.symmEq (.refl _)).eqTrans h)

def atSucc (steps : Proof Δ (Inputs.passes (check k policy) i (root k c a))) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) (.unary .succ i)) := by
  let Q := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := .eq i .zero) (Q := Q) (zeroCases i)
    (castTime (mapOne .succ assumeEq) (atOne _ _ _ _)) ?_
  have e : Proof (Q :: Δ) Q := assumeEq
  exact castTime (mapOne .succ e) (atRoot (reduceSteps e (PRA.under Q steps)))

def accepted (steps : Proof Δ (Inputs.passes (check k policy) i (root k c a))) :
    Proof Δ ((game k).accepts (schedule k policy) (amount c) (root k c a) i) := by
  let Q := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := .eq i .zero) (Q := Q) (zeroCases i)
    (castTime assumeEq (atZero _ _ _ _)) ?_
  have e : Proof (Q :: Δ) Q := assumeEq
  exact castTime e (atSucc (reduceSteps e (PRA.under Q steps)))

def acceptedInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.imp (Inputs.passes (check k policy) (.var 0)
      (root k (.var 2) (.var 1))) ((game k).accepts (schedule k policy)
        (amount (.var 2)) (root k (.var 2) (.var 1)) (.var 0)))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (accepted assumeEq))))


variable {fuel : Program 1}

def prefixTest (k : Nat) (policy : Program 3) (fuel : Program 1) : Program 2 :=
  Program.ifZero.apply₃ ((Inputs.check (check k policy)).apply₂ (.proj 1)
    ((parameter k fuel).apply₁ (.proj 0))) (constNat 2 1) (.zero 2)

def passed (ok : Proof Δ (Inputs.passes (check k policy) i (root k (.unary fuel p) p))) :
    Proof Δ (.eq (.binary (prefixTest k policy fuel) p i) .one) := by
  let ys := args p i
  have input := (unaryComp (Δ := Δ) (parameter k fuel) (.proj 0) ys
    (.equation (.proj 0 ys))).eqTrans (parameterEq k fuel p)
  have test := (binaryComp (Inputs.check (check k policy)) (.proj 1) _ ys
    (.equation (.proj 1 ys)) input).eqTrans ok
  exact (ternaryComp .ifZero _ _ (.zero 2) ys test (numeralEquation ys 1)
    (.equation (.zero ys))).eqTrans (zeroBranch _ _)

def reduction (k : Nat) (policy : Program 3) (fuel : Program 1) : Stopping.Data :=
  ⟨game k, Theory.refute k, predecessor fuel, adapt (schedule k policy) (parameter k fuel),
    prefixTest k policy fuel⟩

def legalFrom (ok : Proof Δ ((game k).accepts (schedule k policy) (amount (.unary fuel p))
    (root k (.unary fuel p) p) i)) :
    Proof Δ ((reduction k policy fuel).legalAt p i) := by
  let f := schedule k policy
  let u := parameter k fuel
  let N := limit (.unary fuel p)
  let snoc := (game k).snoc
  have budget := mapOne .succ (predecessorEq (Δ := Δ) fuel p)
  have eq := (mapThree (Stopping.history snoc (adapt f u)) (.refl i) budget (.refl p)).eqTrans
    ((adaptHistory snoc f u N p i).eqTrans
      (mapThree (Stopping.history snoc f) (.refl i) (.refl N) (parameterEq k fuel p)))
  exact (mapTwo (game k).legal budget eq).eqTrans ok

def legal (ok : Proof Δ (Inputs.passes (check k policy) i (root k (.unary fuel p) p))) :
    Proof Δ ((reduction k policy fuel).legalAt p i) :=
  legalFrom (accepted ok)

open Theory.Compile

/-- This condition concerns command checks only. It contains neither
the legal history predicate nor a stopping assumption. -/
def Prefixes (k : Nat) (policy : Program 3) (fuel : Program 1) :=
  ∀ {n : Nat} {Δ : List (Formula n)} (p i : Term n),
    Proof Δ (certified (.unary (refutation k) p) (gamma k)) →
    Proof Δ (Inputs.passes (check k policy) i (root k (.unary fuel p) p))

def frames (run : Prefixes k policy fuel) : Proof [] (reduction k policy fuel).allFrames := by
  refine .allIntro (.allIntro (.impIntro ?_))
  let p : Term 2 := .var 1
  let i : Term 2 := .var 0
  let Γ := [(reduction k policy fuel).passes p]
  have src := refutationValid (Δ := Γ) (p := p) k assumeEq
  have checked := run p i src
  exact .conjIntro (passed checked) (legal checked)

def consistency (run : Prefixes k policy fuel) : WithStop (game k) (Theory.consistency k) :=
  .mp (.mp (.pra (reduction k policy fuel).eliminate)
    (.instanceFor (reduction k policy fuel).schedule)) (.pra (frames run))


def testAt (k : Nat) (policy : Program 3) (fuel : Program 1) (p i : Term n) :=
  Formula.imp (.eq (.unary (Theory.refute k) p) .one)
    (Inputs.passes (check k policy) i (.unary (parameter k fuel) p))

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
  exact (mapTwo (Inputs.check (check k policy)) (.refl i)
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
  have steps := (mapTwo (Inputs.check (check k policy)) (.refl i)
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
