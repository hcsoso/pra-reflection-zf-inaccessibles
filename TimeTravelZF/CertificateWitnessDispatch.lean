import TimeTravelZF.CertificateWitnessInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open TreeScan.Travel (fst snd pair)
open Walk (Action)
open Recover (fresh)
open Descent (room normalize give take source depth bump bumpNext bumpZero keyEq)

namespace Spec
variable (c : Spec)

def Case (m d x : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (c.prior (WidthScan.key x d) m) → Proof Γ (Bounds.valid c.ar (scope m d) x) →
    Proof Γ (c.output (tuple m) d x)

def changeCase (e : Proof Δ (.eq x y))
    (h : Proof Δ (c.prior (WidthScan.key x d) m))
    (ok : Proof Δ (Bounds.valid c.ar (scope m d) x))
    (r : c.Case m d y) : Proof Δ (c.output (tuple m) d x) :=
  c.move (.refl _) (.refl _) e.symmEq
    (r (.conjIntro h.conjLeft (liveEq (mapTwo (Prefix.before c.test) (keyEq d e) (.refl m)) h.conjRight))
      (Bounds.transport (mapOne c.ar e) ok))

def dispatch (j : Nat) (tag x : Term n)
    (yes : c.Case m d (cons (.numeral j) x))
    (no : c.Case m d (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    c.Case m d (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
  intro Γ h ok
  refine casesOf (zeroCases tag) ?_ ?_
  · have e : Proof (.eq tag .zero :: Γ) (.eq tag .zero) := .logical (.premise .zero)
    have v := bump j e
    rw [bumpZero] at v
    exact c.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ ok) yes
  · let E := Formula.eq tag (.unary .succ (.unary .pred tag))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have v := bump j e
    rw [bumpNext] at v
    exact c.changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ ok) no

def impossible (bad : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary c.ar x) .zero)) :
    c.Case m d x := fun _ ok => .absurd (.impElim (needLive ok) bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, c.Case m d (Translation.split (.numeral j) a b)) :
    c.Case m d (cons (.numeral j) x) := by
  intro Γ h ok
  exact c.changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h ok (r _ _)

def assemble (zero : ∀ {j : Nat} {Γ : List (Formula j)}, Proof Γ (.eq (.unary c.ar .zero) .zero))
    (r : ∀ {j : Nat} (m d tag x : Term j), c.Case m d (cons tag x)) : c.Local := by
  intro j Γ m d x h
  let E := Bounds.valid c.ar (scope m d) x
  have ok : Proof (E :: Γ) E := .logical (.premise .zero)
  have nz : Proof (E :: Γ) (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ (needLive ok))
      ((mapOne c.ar (.logical (.premise .zero))).eqTrans zero))
  exact .impIntro (c.changeCase (PairRange.nonempty nz).symmEq (PRA.under _ h) ok (r _ _ _ _))

end Spec

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen