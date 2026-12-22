import TimeTravelZF.CertificateSessionMinimumSeedScannerClaim
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open Lifting (ensure flagLive)
def change (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (ok : Proof Δ (expression d x)) (r : Case m d y terms) :
    Proof Δ (symbolOk d (out x)) :=
  (mapTwo Symbol.valid (mapOne compiler e) (.refl d)).eqTrans
    ((r (changeEarlier e h)).impElim ((mapTwo Expression.valid e.symmEq (.refl _)).eqTrans ok))

def Route (s f : Program 2) (m d a x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (gets s f (cons a x) d .one) →
    Proof Γ (earlier (WidthScan.key (cons a x) d) m) →
    Proof Γ (expression d (cons a x)) → Proof Γ (symbolOk d (out (cons a x)))

def reject : Route s (.zero 2) m d a x := by
  intro Γ h _ _
  exact .absurd (.impElim (.succNotZero .zero)
    (h.symmEq.eqTrans (.equation (.zero (env s (cons a x) d)))))

def route (j : Nat) (yes : Case m d (cons (.numeral j) x) terms)
    (no : Route s g m d a x) : Route s (Symbol.branch j f g) m d a x := by
  intro Γ h old ok
  let ρ := env s (cons a x) d
  let b := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app b ρ) .zero) ?_ ?_
  · have e := takeZero b g f ρ (Δ := Formula.eq (.app b ρ) .zero :: Γ)
      (.logical (.premise .zero)) (.refl _)
    exact no (e.symmEq.eqTrans (PRA.under _ h)) (PRA.under _ old) (PRA.under _ ok)
  · have eq := flagLive (Δ := nonzeroTerm (.app b ρ) :: Γ)
      (MP.left (sourceAt s (cons a x) d)) (constantAt j ρ) (.logical (.premise .zero))
    exact change (mapTwo .nodeCode eq (.refl x)) (PRA.under _ old) (PRA.under _ ok) yes

def dispatch (s f : Program 2)
    (opening : ∀ {Γ : List (Formula n)} (x w : Term n),
      Proof Γ (.eq (.binary Expression.valid x w) .one) → Proof Γ (gets s (Symbol.ensure X f) x w .one))
    (r : ∀ a x : Term n, Route s f m d a x) (x : Term n) :
    Case m d x terms := by
  intro Γ old
  let H := Formula.eq (.binary Expression.valid x d) .one
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have split := (ensure (sourceAt s _ _) (opening _ _ ok)).conjLeft
  refine .impIntro (change (PairRange.nonempty split).symmEq (PRA.under _ old) ok ?_)
  intro Ω ih
  refine .impIntro ?_
  let y := cons (.unary .leftCode (.unary .pred x)) (.unary .rightCode (.unary .pred x))
  have good : Proof (Formula.eq (.binary Expression.valid y d) .one :: Ω)
      (.eq (.binary Expression.valid y d) .one) := .logical (.premise .zero)
  exact r _ _ (ensure (sourceAt s _ _) (opening _ _ good)).conjRight (PRA.under _ ih) good



def varCase (m d x : Term n) : Case m d (cons .zero x) terms := by
  intro Γ _
  exact .impIntro (SeedSymbols.move (literal x) (projection (Lifting.varBound assumeEq)))

def appCase (m d a b x : Term n) : Case m d (appCode a b x) terms := by
  intro Γ ih
  let H := expression d (appCode a b x)
  have h := appParts (Δ := H :: Γ) (w := d) (a := a) (b := b) (x := x) assumeEq
  have r := (use (PRA.under H ih) (WidthScan.less d (appBound a b x))).conjRight
  have v := r.impElim (liveEq h.conjRight.symmEq (.succNotZero a))
  exact .impIntro (SeedSymbols.move (application a b x) (Parameter.composition h.conjLeft (v.eqTrans h.conjRight)))

def appNode (m d x : Term n) : Case m d (cons .one x) terms := by
  intro Γ ih
  let H := expression d (cons .one x)
  have ok : Proof (H :: Γ) H := assumeEq
  exact .impIntro (change (appShape ok) (PRA.under _ ih) ok (appCase _ _ _ _ _))

def termCase (m d x : Term n) : Case m d x terms :=
  dispatch Expression.step termCases classify
    (fun _ _ => route 0 (varCase _ _ _) (route 1 (appNode _ _ _) reject)) x

end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
