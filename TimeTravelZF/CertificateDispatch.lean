import TimeTravelZF.CertificateDescent

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descent
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

def atoms : Spec := ⟨atomArity, Target.atomP, Sentence.valid⟩

def keyEq (d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (WidthScan.key x d) (WidthScan.key y d)) :=
  mapTwo .pairCode e (mapTwo .add e (mapTwo .add e (.refl d)))

def bump (j : Nat) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Nat.repeat (Term.unary .succ) j x) (Nat.repeat (Term.unary .succ) j y)) := by
  match j with
  | 0 => exact e
  | i+1 => exact mapOne .succ (bump i e)

theorem bumpNext (j : Nat) (x : Term n) :
    Nat.repeat (Term.unary .succ) j (.unary .succ x) =
      Nat.repeat (Term.unary .succ) (j+1) x := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (Term.unary .succ) ih

theorem bumpZero (j : Nat) :
    Nat.repeat (Term.unary .succ) j (Term.zero (n := n)) = .numeral j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (Term.unary .succ) ih

namespace Spec
variable (c : Spec)

def Case (m d x : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (c.prior (WidthScan.key x d) m) → Proof Γ (Bounds.valid c.ar (room m d) x) →
    Proof Γ (c.output (room m d) d x)

def changeCase (e : Proof Δ (.eq x y))
    (h : Proof Δ (c.prior (WidthScan.key x d) m))
    (ok : Proof Δ (Bounds.valid c.ar (room m d) x))
    (r : c.Case m d y) : Proof Δ (c.output (room m d) d x) :=
  (mapTwo c.check (mapTwo c.tr e (.refl _)) (.refl _)).eqTrans
    (r (liveEq (mapTwo (Prefix.before c.test) (keyEq d e) (.refl m)) h)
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
  let E := Bounds.valid c.ar (room m d) x
  have ok : Proof (E :: Γ) E := .logical (.premise .zero)
  have nz : Proof (E :: Γ) (nonzeroTerm x) :=
    .impIntro (.impElim (PRA.under _ (needLive ok))
      ((mapOne c.ar (.logical (.premise .zero))).eqTrans zero))
  exact .impIntro (c.changeCase (PairRange.nonempty nz).symmEq (PRA.under _ h) ok (r _ _ _ _))

end Spec
end TimeTravelZF.Arithmetic.Certificate.Descent