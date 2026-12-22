import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainLevelsCells
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {o m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

open SeedDescent.DepthFold (Check six depth level smaller)
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.term Test.termEq)
set_option maxRecDepth 8000
set_option pp.maxSteps 100

open Arity.Script (item paired payload)
open TimeTravelZF.Aux.Replay.Numeric.Internal.Script.Scan (scopeValue nonzeroTerm)
variable {p q : Term n}
variable {c : Check} {j : Fin 12}
structure Plan (c : Check) where
  cell : ∀ j, Cell c j
namespace Plan
variable (P : Plan c)

def menu (i : Nat) : Nat → Program 2
  | 0 => .zero 2
  | l+1 => if h : i < 12 then choose i (P.cell ⟨i,h⟩).branch (menu (i+1) l) else .zero 2

def machine := P.menu 0 12

def select (i len : Nat) (lo : i ≤ j.val) (hi : j.val < i + len)
    (h : Proof Δ (reads f m d o (cons (.numeral j.val) x) (P.cell j).branch t)) :
    Proof Δ (reads f m d o (cons (.numeral j.val) x) (P.menu i len) t) := by
  induction len generalizing i with
  | zero => omega
  | succ len ih =>
    rw [menu,dite_eq_left (show i < 12 by omega)]
    by_cases eq : i = j.val
    · subst i
      exact hit _ _ h
    · exact skip (by omega : i < j.val) _ (ih _ (by omega) (by omega))

def spec : Spec := ⟨Arity.code,c.test P.machine⟩
def issue (j : Fin 12) (x y : Term n) (eq : (if paired j then y else x) = y)
    (ok : Proof Δ (valid (room m d) (item j x y)))
    (h : Proof Δ (need c j m d o x y (lhs P.machine j m d o x y) (rhs P.machine j m d o x y))) :
    Proof Δ (P.spec.output m d o (item j x y)) := by
  have a := (P.cell j).read (Δ := Δ) P.machine m d o x y
  rw [eq] at a
  have r := P.select (j := j) (x := Arity.Script.payload j x y) 0 12 (by omega) (by omega) a
  exact c.encode (SeedDescent.DepthFold.close r) ((P.cell j).use ok h)

def nodes (m d o t x : Term n) : P.spec.Case m d o (cons t x) := by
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
    have ih := P.spec.usePrior h (WidthScan.less d (WidthScan.less o (rightBound _ _)))
    exact P.issue 8 x x rfl ok (c.decode (s := P.machine) (ih.impElim (Bounds.transport (neg x) ok)))
  refine P.spec.dispatch 9 _ x (P.spec.unpack 9 x ?_) ?_
  · intro a b Γ h ok
    have l := Bounds.splitAt (join a b) ok
    have p₁ := P.spec.usePrior h (WidthScan.less d (WidthScan.less o (Translation.lhsLt _ _ _)))
    have p₂ := P.spec.usePrior h (WidthScan.less d (WidthScan.less o (Translation.rhsLt _ _ _)))
    exact P.issue 9 a b rfl ok (.conjIntro (c.decode (s := P.machine) (p₁.impElim l.conjLeft))
      (c.decode (s := P.machine) (p₂.impElim l.conjRight)))
  refine P.spec.dispatch 10 _ x ?_ ?_
  · intro Γ h ok
    have ih := P.spec.usePrior h (WidthScan.less d (WidthScan.deeper o (rightBound _ _)))
    exact P.issue 10 x x rfl ok (c.decode (s := P.machine) (ih.impElim (Bounds.transport (obj x) ok)))
  refine P.spec.dispatch 11 _ x ?_ ?_
  · intro Γ h ok
    have ih := P.spec.usePrior h (WidthScan.deeper d (WidthScan.less o (rightBound _ _)))
    have inner := widen (addSucc (fst m) d).symmEq (Arity.child ok)
    exact P.issue 11 x x rfl ok (c.decode (s := P.machine) (ih.impElim inner))
  exact P.spec.impossible (Bounds.overflow rows _ x)

def prove (o : Term n) (ok : Proof Δ (valid (room m d) x)) :
    Proof Δ (accepts c m d o x (run P.machine m d o x)) :=
  c.decode ((P.spec.prove (P.spec.assemble (Bounds.nullEq rows) P.nodes) m d o x).impElim ok)
end Plan

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
