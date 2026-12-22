import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainSyntax
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Script
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel (pair fst snd)
open Translation (split)
open SeedDescent.DepthFold (Check run reads leafEq bothEq binderEq unaryEq doubleEq singleEq six)
open Script.Scan (nonzeroTerm scopeValue)
variable {n r : Nat} {Δ : List (Formula n)}
variable {m d a b x y p q t : Term n} {f : Program 2}
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option pp.maxSteps 110

variable {c : Check} {j : Fin 12}
structure Plan (c : Check) where
  cell : ∀ j, Cell c j
namespace Plan
variable (P : Plan c)

def menu (i : Nat) : Nat → Program 2
  | 0 => .zero 2
  | l+1 => if h : i < 12 then SeedDescent.DepthFold.choose i (P.cell ⟨i,h⟩).branch (menu (i+1) l) else .zero 2

def machine := P.menu 0 12

def select (i len : Nat) (lo : i ≤ j.val) (hi : j.val < i + len)
    (h : Proof Δ (SeedDescent.DepthFold.reads f m d (cons (.numeral j.val) x) (P.cell j).branch t)) :
    Proof Δ (SeedDescent.DepthFold.reads f m d (cons (.numeral j.val) x) (P.menu i len) t) := by
  induction len generalizing i with
  | zero => omega
  | succ len ih =>
    rw [menu,dite_eq_left (show i < 12 by omega)]
    by_cases eq : i = j.val
    · subst i
      exact SeedDescent.DepthFold.hit _ _ h
    · exact SeedDescent.DepthFold.skip (by omega : i < j.val) _ (ih _ (by omega) (by omega))

def spec : SeedDescent.Spec := ⟨Arity.code,c.test P.machine⟩
def issue (j : Fin 12) (x y : Term n) (eq : (if paired j then y else x) = y)
    (ok : Proof Δ (valid (SeedDescent.room m d) (item j x y)))
    (h : Proof Δ (need c j m d x y (lhs P.machine j m d x y) (rhs P.machine j m d x y))) :
    Proof Δ (P.spec.output m d (item j x y)) := by
  have a := (P.cell j).read (Δ := Δ) P.machine m d x y
  rw [eq] at a
  have r := P.select (j := j) (x := payload j x y) 0 12 (by omega) (by omega) a
  exact c.encode (SeedDescent.DepthFold.close r) ((P.cell j).use ok h)

def nodes (m d t x : Term n) : P.spec.Case m d (cons t x) := by
  refine P.spec.dispatch 0 t x (P.spec.unpack 0 x ?_) ?_
  · intro a b Γ _ ok
    exact P.issue 0 a b rfl ok (.refl _)
  refine P.spec.dispatch 1 _ x (P.spec.unpack 1 x ?_) ?_
  · intro a b Γ _ ok
    exact P.issue 1 a b rfl ok (.refl _)
  refine P.spec.dispatch 2 _ x (P.spec.unpack 2 x ?_) ?_
  · intro a b Γ _ ok
    exact P.issue 2 a b rfl ok (.refl _)
  refine P.spec.dispatch 3 _ x ?_ ?_
  · intro Γ _ ok
    exact P.issue 3 x x rfl ok (.refl _)
  refine P.spec.dispatch 4 _ x ?_ ?_
  · intro Γ _ ok
    exact P.issue 4 x x rfl ok (.refl _)
  refine P.spec.dispatch 5 _ x (P.spec.unpack 5 x ?_) ?_
  · intro a b Γ _ ok
    exact P.issue 5 a b rfl ok (.refl _)
  refine P.spec.dispatch 6 _ x (P.spec.unpack 6 x ?_) ?_
  · intro a b Γ _ ok
    exact P.issue 6 a b rfl ok (.refl _)
  refine P.spec.dispatch 7 _ x (P.spec.unpack 7 x ?_) ?_
  · intro a b Γ _ ok
    exact P.issue 7 a b rfl ok (.refl _)
  refine P.spec.dispatch 8 _ x ?_ ?_
  · intro Γ h ok
    have ih := P.spec.usePrior h (WidthScan.less d (rightBound _ _))
    exact P.issue 8 x x rfl ok (c.decode (s := P.machine) (ih.impElim (Bounds.transport (neg x) ok)))
  refine P.spec.dispatch 9 _ x (P.spec.unpack 9 x ?_) ?_
  · intro a b Γ h ok
    have l := Bounds.splitAt (join a b) ok
    have p₁ := P.spec.usePrior h (WidthScan.less d (Translation.lhsLt _ _ _))
    have p₂ := P.spec.usePrior h (WidthScan.less d (Translation.rhsLt _ _ _))
    exact P.issue 9 a b rfl ok (.conjIntro (c.decode (s := P.machine) (p₁.impElim l.conjLeft))
      (c.decode (s := P.machine) (p₂.impElim l.conjRight)))
  refine P.spec.dispatch 10 _ x ?_ ?_
  · intro Γ h ok
    have ih := P.spec.usePrior h (WidthScan.less d (rightBound _ _))
    exact P.issue 10 x x rfl ok (c.decode (s := P.machine) (ih.impElim (Bounds.transport (obj x) ok)))
  refine P.spec.dispatch 11 _ x ?_ ?_
  · intro Γ h ok
    have ih := P.spec.usePrior h (WidthScan.deeper d (rightBound _ _))
    have inner := widen (addSucc (fst m) d).symmEq (child ok)
    exact P.issue 11 x x rfl ok (c.decode (s := P.machine) (ih.impElim inner))
  exact P.spec.impossible (Bounds.overflow rows _ x)

def prove (ok : Proof Δ (valid (SeedDescent.room m d) x)) :
    Proof Δ (c.accepts m d x (run P.machine m d x)) :=
  c.decode ((P.spec.prove (P.spec.assemble (Bounds.nullEq rows) P.nodes) m d x).impElim ok)
end Plan
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Script
