import TimeTravelZF.CertificateInstanceClaim

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Instancing
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (count)

open TreeScan.Travel (fst snd pair)
open Lifting (ensure flagLive)

def changeEarlier (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m)) :
    Proof Δ (earlier (WidthScan.key y d) m) :=
  .conjIntro h.conjLeft (liveEq (mapTwo (Prefix.before test) (Descent.keyEq d e) (.refl m)) h.conjRight)

def Preserve (p : Program 2) (u : Kind) (m d x : Term n) :=
  Formula.imp (.eq (.binary p x (origin m d)) .one)
    (.eq (.binary p (transform m u x d) (target m d)) .one)

variable {p : Program 2} {u : Kind}

def change (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (ok : Proof Δ (.eq (.binary p x (origin m d)) .one)) (r : Case m d y (Preserve p u)) :
    Proof Δ (.eq (.binary p (transform m u x d) (target m d)) .one) :=
  (mapTwo p (move m u e (.refl _)) (.refl _)).eqTrans
    ((r (changeEarlier e h)).impElim ((mapTwo p e.symmEq (.refl _)).eqTrans ok))

def Route (p : Program 2) (u : Kind) (s f : Program 2) (m d a x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (gets s f (cons a x) (origin m d) .one) →
    Proof Γ (earlier (WidthScan.key (cons a x) d) m) →
    Proof Γ (.eq (.binary p (cons a x) (origin m d)) .one) →
    Proof Γ (.eq (.binary p (transform m u (cons a x) d) (target m d)) .one)

def reject : Route p u s (.zero 2) m d a x := by
  intro Γ h _ _
  exact .absurd (.impElim (.succNotZero .zero)
    (h.symmEq.eqTrans (.equation (.zero (env s (cons a x) (origin m d))))))

def route (j : Nat) (yes : Case m d (cons (.numeral j) x) (Preserve p u))
    (no : Route p u s g m d a x) : Route p u s (Symbol.branch j f g) m d a x := by
  intro Γ h old ok
  let ρ := env s (cons a x) (origin m d)
  let b := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app b ρ) .zero) ?_ ?_
  · have e := takeZero b g f ρ (Δ := Formula.eq (.app b ρ) .zero :: Γ)
      (.logical (.premise .zero)) (.refl _)
    exact no (e.symmEq.eqTrans (PRA.under _ h)) (PRA.under _ old) (PRA.under _ ok)
  · have eq := flagLive (Δ := nonzeroTerm (.app b ρ) :: Γ)
      (MP.left (sourceAt s (cons a x) (origin m d))) (constantAt j ρ) (.logical (.premise .zero))
    exact change (mapTwo .nodeCode eq (.refl x)) (PRA.under _ old) (PRA.under _ ok) yes

def dispatch (p : Program 2) (u : Kind) (s f : Program 2)
    (opening : ∀ {Γ : List (Formula n)} (x w : Term n),
      Proof Γ (.eq (.binary p x w) .one) → Proof Γ (gets s (Symbol.ensure X f) x w .one))
    (r : ∀ a x : Term n, Route p u s f m d a x) (x : Term n) :
    Case m d x (Preserve p u) := by
  intro Γ old
  let H := Formula.eq (.binary p x (origin m d)) .one
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have split := (ensure (sourceAt s _ _) (opening _ _ ok)).conjLeft
  refine .impIntro (change (PairRange.nonempty split).symmEq (PRA.under _ old) ok ?_)
  intro Ω ih
  refine .impIntro ?_
  let y := cons (.unary .leftCode (.unary .pred x)) (.unary .rightCode (.unary .pred x))
  have good : Proof (Formula.eq (.binary p y (origin m d)) .one :: Ω)
      (.eq (.binary p y (origin m d)) .one) := .logical (.premise .zero)
  exact r _ _ (ensure (sourceAt s _ _) (opening _ _ good)).conjRight (PRA.under _ ih) good

end TimeTravelZF.Arithmetic.Certificate.Instancing
