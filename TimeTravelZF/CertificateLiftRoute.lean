import TimeTravelZF.CertificateLiftClaim

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Lifting
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

def oneLive (h : Proof Δ (.eq x .one)) : Proof Δ (nonzeroTerm x) :=
  liveEq h.symmEq (.succNotZero .zero)

def ensure {ρ : Fin 2 → Term n}
    (p : Proof Δ (.eq (.app f ρ) x)) (h : Proof Δ (.eq (.app (Symbol.ensure f g) ρ) .one)) :
    Proof Δ (.conj (nonzeroTerm x) (.eq (.app g ρ) .one)) := by
  have e := ternaryComp .ifZero f (.zero 2) g ρ p (.equation (.zero ρ)) (.refl _)
  have u := needLive (oneLive (e.symmEq.eqTrans h))
  exact .conjIntro u ((Script.Scan.passLive u).symmEq.eqTrans (e.symmEq.eqTrans h))

def flagLive {ρ : Fin 2 → Term n}
    (p : Proof Δ (.eq (.app f ρ) x)) (q : Proof Δ (.eq (.app g ρ) y))
    (h : Proof Δ (nonzeroTerm (.app (Symbol.flag f g) ρ))) : Proof Δ (.eq x y) := by
  have v := liveEq (gateEquation _ _ _ ρ p q) h
  have l := Script.Scan.needZero v
  have r := Script.Scan.needZero
    (liveEq ((mapThree .ifZero l (.refl _) (.refl .zero)).eqTrans (zeroBranch _ _)) v)
  exact bothSubZero l r

def changeEarlier (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m)) :
    Proof Δ (earlier (WidthScan.key y d) m) :=
  liveEq (mapTwo (Prefix.before test) (Descent.keyEq d e) (.refl m)) h

def Preserve (p u : Program 2) (m d x : Term n) :=
  Formula.imp (.eq (.binary p x (room m d)) .one)
    (.eq (.binary p (.binary u x d) (.unary .succ (room m d))) .one)

variable {p u : Program 2}

def change (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (ok : Proof Δ (.eq (.binary p x (room m d)) .one)) (r : Case m d y (Preserve p u)) :
    Proof Δ (.eq (.binary p (.binary u x d) (.unary .succ (room m d))) .one) :=
  (mapTwo p (mapTwo u e (.refl _)) (.refl _)).eqTrans
    ((r (changeEarlier e h)).impElim ((mapTwo p e.symmEq (.refl _)).eqTrans ok))

def Route (p u s f : Program 2) (m d a x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (gets s f (cons a x) (room m d) .one) →
    Proof Γ (earlier (WidthScan.key (cons a x) d) m) →
    Proof Γ (.eq (.binary p (cons a x) (room m d)) .one) →
    Proof Γ (.eq (.binary p (.binary u (cons a x) d) (.unary .succ (room m d))) .one)

def reject : Route p u s (.zero 2) m d a x := by
  intro Γ h _ _
  exact .absurd (.impElim (.succNotZero .zero)
    (h.symmEq.eqTrans (.equation (.zero (env s (cons a x) (room m d))))))

def route (j : Nat) (yes : Case m d (cons (.numeral j) x) (Preserve p u))
    (no : Route p u s g m d a x) : Route p u s (Symbol.branch j f g) m d a x := by
  intro Γ h old ok
  let ρ := env s (cons a x) (room m d)
  let b := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app b ρ) .zero) ?_ ?_
  · have e := takeZero b g f ρ (Δ := Formula.eq (.app b ρ) .zero :: Γ)
      (.logical (.premise .zero)) (.refl _)
    exact no (e.symmEq.eqTrans (PRA.under _ h)) (PRA.under _ old) (PRA.under _ ok)
  · have eq := flagLive (Δ := nonzeroTerm (.app b ρ) :: Γ)
      (MP.left (sourceAt s (cons a x) (room m d))) (constantAt j ρ) (.logical (.premise .zero))
    exact change (mapTwo .nodeCode eq (.refl x)) (PRA.under _ old) (PRA.under _ ok) yes

def dispatch (p u s f : Program 2)
    (opening : ∀ {Γ : List (Formula n)} (x w : Term n),
      Proof Γ (.eq (.binary p x w) .one) → Proof Γ (gets s (Symbol.ensure X f) x w .one))
    (r : ∀ a x : Term n, Route p u s f m d a x) (x : Term n) :
    Case m d x (Preserve p u) := by
  intro Γ old
  let H := Formula.eq (.binary p x (room m d)) .one
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have split := (ensure (sourceAt s _ _) (opening _ _ ok)).conjLeft
  refine .impIntro (change (PairRange.nonempty split).symmEq (PRA.under _ old) ok ?_)
  intro Ω ih
  refine .impIntro ?_
  let y := cons (.unary .leftCode (.unary .pred x)) (.unary .rightCode (.unary .pred x))
  have good : Proof (Formula.eq (.binary p y (room m d)) .one :: Ω)
      (.eq (.binary p y (room m d)) .one) := .logical (.premise .zero)
  exact r _ _ (ensure (sourceAt s _ _) (opening _ _ good)).conjRight (PRA.under _ ih) good

end TimeTravelZF.Arithmetic.Certificate.Lifting
