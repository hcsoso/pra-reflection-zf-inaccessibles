import TimeTravelZF.CertificateInertClaim

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Inert
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (ensure flagLive)

def changeEarlier (sub : Bool) (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier sub (WidthScan.key x d) m)) :
    Proof Δ (earlier sub (WidthScan.key y d) m) :=
  liveEq (mapTwo (Prefix.before (test sub)) (Descent.keyEq d e) (.refl m)) h

def Preserve (sub : Bool) (p : Program 2) (u : Kind) (m d x : Term n) :=
  Formula.imp (.eq (.binary p x d) .one)
    (.eq (transform sub u m x d) x)

variable {p : Program 2} {u : Kind}

def change (sub : Bool) (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier sub (WidthScan.key x d) m))
    (ok : Proof Δ (.eq (.binary p x d) .one)) (r : Case sub m d y (Preserve sub p u)) :
    Proof Δ (.eq (transform sub u m x d) x) :=
  (move sub u m e (.refl d)).eqTrans
    (((r (changeEarlier sub e h)).impElim ((mapTwo p e.symmEq (.refl _)).eqTrans ok)).eqTrans e.symmEq)

def Route (sub : Bool) (p : Program 2) (u : Kind) (s f : Program 2) (m d a x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (gets s f (cons a x) d .one) →
    Proof Γ (earlier sub (WidthScan.key (cons a x) d) m) →
    Proof Γ (.eq (.binary p (cons a x) d) .one) →
    Proof Γ (.eq (transform sub u m (cons a x) d) (cons a x))

def reject (sub : Bool) : Route sub p u s (.zero 2) m d a x := by
  intro Γ h _ _
  exact .absurd (.impElim (.succNotZero .zero)
    (h.symmEq.eqTrans (.equation (.zero (env s (cons a x) d)))))

def route (sub : Bool) (j : Nat) (yes : Case sub m d (cons (.numeral j) x) (Preserve sub p u))
    (no : Route sub p u s g m d a x) : Route sub p u s (Symbol.branch j f g) m d a x := by
  intro Γ h old ok
  let ρ := env s (cons a x) d
  let b := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app b ρ) .zero) ?_ ?_
  · have e := takeZero b g f ρ (Δ := Formula.eq (.app b ρ) .zero :: Γ)
      (.logical (.premise .zero)) (.refl _)
    exact no (e.symmEq.eqTrans (PRA.under _ h)) (PRA.under _ old) (PRA.under _ ok)
  · have eq := flagLive (Δ := nonzeroTerm (.app b ρ) :: Γ)
      (MP.left (sourceAt s (cons a x) d)) (constantAt j ρ) (.logical (.premise .zero))
    exact change sub (mapTwo .nodeCode eq (.refl x)) (PRA.under _ old) (PRA.under _ ok) yes

def dispatch (sub : Bool) (p : Program 2) (u : Kind) (s f : Program 2)
    (opening : ∀ {Γ : List (Formula n)} (x w : Term n),
      Proof Γ (.eq (.binary p x w) .one) → Proof Γ (gets s (Symbol.ensure X f) x w .one))
    (r : ∀ a x : Term n, Route sub p u s f m d a x) (x : Term n) :
    Case sub m d x (Preserve sub p u) := by
  intro Γ old
  let H := Formula.eq (.binary p x d) .one
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have split := (ensure (sourceAt s _ _) (opening _ _ ok)).conjLeft
  refine .impIntro (change sub (PairRange.nonempty split).symmEq (PRA.under _ old) ok ?_)
  intro Ω ih
  refine .impIntro ?_
  let y := cons (.unary .leftCode (.unary .pred x)) (.unary .rightCode (.unary .pred x))
  have good : Proof (Formula.eq (.binary p y d) .one :: Ω)
      (.eq (.binary p y d) .one) := .logical (.premise .zero)
  exact r _ _ (ensure (sourceAt s _ _) (opening _ _ good)).conjRight (PRA.under _ ih) good


end TimeTravelZF.Arithmetic.Certificate.Inert