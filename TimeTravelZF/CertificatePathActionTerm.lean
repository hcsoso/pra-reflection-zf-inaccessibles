import TimeTravelZF.CertificatePathAction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion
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


open Recover (ref)
open Walk (Action)
open TreeScan (incBound withinFromSub extendBound)
open Lifting (appShape appParts appBound termCases classify listEq listTail moveCount ensure flagLive)
variable {t j : Term n} {bck : Bool}

variable {p : Params n}

def change (e : Proof Δ (.eq x y)) (h : Earlier Δ bck p x)
    (ok : Proof Δ (expression p.w x)) (r : Case bck p y termClaim) :
    Proof Δ (eqT bck p x) :=
  (Template.Root.congr (op bck p) p.j (mapTwo Substitution.raise (.refl _) e)).eqTrans
    (((r (changeEarlier e h)).impElim ((mapTwo Expression.valid e.symmEq (.refl _)).eqTrans ok)).eqTrans
      (mapTwo Substitution.raise (.refl _) e.symmEq))

def Route (bck : Bool) (p : Params n) (f : Program 2) (a x : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (gets Expression.step f (cons a x) p.w .one) →
    Earlier Γ bck p (cons a x) →
    Proof Γ (expression p.w (cons a x)) →
    Proof Γ (eqT bck p (cons a x))

def reject : Route bck p (.zero 2) a x := by
  intro Γ h _ _
  exact .absurd (.impElim (.succNotZero .zero)
    (h.symmEq.eqTrans (.equation (.zero (env Expression.step (cons a x) p.w)))))

def route (j : Nat) (yes : Case bck p (cons (.numeral j) x) termClaim)
    (no : Route bck p g a x) : Route bck p (Symbol.branch j f g) a x := by
  intro Γ h old ok
  let ρ := env Expression.step (cons a x) p.w
  let b := Symbol.flag (lhs X) (constNat 2 j)
  refine TreeScan.Orient.split (.eq (.app b ρ) .zero) ?_ ?_
  · have e := takeZero b g f ρ (Δ := Formula.eq (.app b ρ) .zero :: Γ)
      (.logical (.premise .zero)) (.refl _)
    exact no (e.symmEq.eqTrans (PRA.under _ h)) (old.push _) (PRA.under _ ok)
  · have eq := flagLive (Δ := nonzeroTerm (.app b ρ) :: Γ)
      (MP.left (sourceAt Expression.step (cons a x) p.w)) (constantAt j ρ) (.logical (.premise .zero))
    exact change (mapTwo .nodeCode eq (.refl x)) (old.push _) (PRA.under _ ok) yes


def varCase (bck : Bool) (p : Params n) (x : Term n) :
    Case bck p (cons .zero x) termClaim :=
  fun h => .impIntro (atRef bck x (PRA.under _ h.le))

def appCase (bck : Bool) (p : Params n) (a b x : Term n) :
    Case bck p (appCode a b x) termClaim := by
  intro Γ ih
  let H := expression p.w (appCode a b x)
  have h := appParts (Δ := H :: Γ) (w := p.w) (a := a) (b := b) (x := x)
    (.logical (.premise .zero))
  have r := ih.all (Γ := H :: Γ) (fun z => PRA.under _ z) (appBound a b x)
  have v := r.conjRight.impElim (liveEq h.conjRight.symmEq (.succNotZero a))
  exact .impIntro ((Template.Root.congr (op bck p) p.j (raiseApp _ _ _ _)).eqTrans
    ((Template.Root.app _ _ _ v).eqTrans (raiseApp _ _ _ _).symmEq))

def appNode (bck : Bool) (p : Params n) (x : Term n) :
    Case bck p (cons .one x) termClaim := by
  intro Γ ih
  let H := expression p.w (cons .one x)
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (change (appShape ok) (ih.push _) ok (appCase _ _ _ _ _))

def termCase (bck : Bool) (p : Params n) (x : Term n) : Case bck p x termClaim := by
  intro Γ old
  let H := expression p.w x
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have split := (ensure (sourceAt Expression.step _ _) (classify _ _ ok)).conjLeft
  refine .impIntro (change (PairRange.nonempty split).symmEq (old.push _) ok ?_)
  intro Ω ih
  refine .impIntro ?_
  let y := cons (.unary .leftCode (.unary .pred x)) (.unary .rightCode (.unary .pred x))
  have good : Proof (expression p.w y :: Ω) (expression p.w y) := .logical (.premise .zero)
  have r : Route bck p termCases (.unary .leftCode (.unary .pred x))
      (.unary .rightCode (.unary .pred x)) :=
    route 0 (varCase _ _ _) (route 1 (appNode _ _ _) reject)
  exact r (ensure (sourceAt Expression.step _ _) (classify _ _ good)).conjRight (ih.push _) good

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion