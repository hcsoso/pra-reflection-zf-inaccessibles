import TimeTravelZF.BoundaryLaunchParameter
import TimeTravelZF.BoundaryTheoryPrograms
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

variable {fuel : Program 1} {extra : Program 3}

def predecessor (fuel : Program 1) := Program.succ.apply₁ (Program.succ.apply₁ fuel)

def predecessorEq (fuel : Program 1) (p : Term n) :
    Proof Δ (.eq (.unary (predecessor fuel) p) (amount (.unary fuel p))) := by
  let ys : Fin 1 → Term n := Fin.cases p Fin.elim0
  exact unaryComp .succ _ ys (unaryComp .succ fuel ys (.refl _))

def prefixTest (k : Nat) (policy : Program 3) (fuel : Program 1) : Program 2 :=
  Program.ifZero.apply₃ ((Inputs.check (checkCode k policy)).apply₂ (.proj 1)
    ((parameter k fuel).apply₁ (.proj 0))) (constNat 2 1) (.zero 2)

def passed (ok : Proof Δ (Inputs.passes (checkCode k policy) i (root k (.unary fuel p) p))) :
    Proof Δ (.eq (.binary (prefixTest k policy fuel) p i) .one) := by
  let ys := args p i
  have input := (unaryComp (Δ := Δ) (parameter k fuel) (.proj 0) ys
    (.equation (.proj 0 ys))).eqTrans (parameterEq k fuel p)
  have test := (binaryComp (Inputs.check (checkCode k policy)) (.proj 1) _ ys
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

def legal (ok : Proof Δ (Inputs.passes (checkCode k policy) i (root k (.unary fuel p) p))) :
    Proof Δ ((reduction k policy fuel).legalAt p i) :=
  legalFrom (accepted ok)

open Theory.Compile

/-- This condition concerns command checks only. It contains neither
the legal history predicate nor a stopping assumption. -/
def Prefixes (k : Nat) (policy : Program 3) (fuel : Program 1) :=
  ∀ {n : Nat} {Δ : List (Formula n)} (p i : Term n),
    Proof Δ (certified (.unary (refutation k) p) (gamma k)) →
    Proof Δ (Inputs.passes (checkCode k policy) i (root k (.unary fuel p) p))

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

def fromRule (rule : Rule k policy extra)
    (start : ∀ {n : Nat} {Δ : List (Formula n)} (p i : Term n),
      Proof Δ (certified (.unary (refutation k) p) (gamma k)) →
      Proof Δ (holds extra (root k (.unary fuel p) p) i .zero)) :
    Prefixes k policy fuel :=
  fun p i src => verified rule (incomingRoot k (.unary fuel p) p) (start p i src)

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
