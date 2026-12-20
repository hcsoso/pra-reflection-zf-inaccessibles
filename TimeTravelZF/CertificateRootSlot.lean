import TimeTravelZF.CertificateRootBinding

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Scan.MP Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open RootCode (arguments advance root)
variable {n : Nat} {Δ : List (Formula n)} {x y i w d a b t : Term n}

def congr (r : Action n) (d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (r.term d x) (r.term d y)) := by
  match r with
  | .shift => exact mapOne .leftCode (mapTwo (Indexed.scan Shift.step) e (.refl d))
  | .inst t => exact mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step) e (.refl d) (.refl t))

def app (r : Action n) (a b : Term n) (h : Proof Δ (.eq (r.vector d x) y)) :
    Proof Δ (.eq (r.term d (appCode a b x)) (appCode a b y)) :=
  (r.application _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) h)))

def fixedZero (r : Action n) (d : Term n) :
    Proof Δ (.eq (r.term d zeroCode) zeroCode) := by
  have e := Standard.zero (Δ := Δ) (Standard.noSlots (n := n))
  exact (congr r d e.symmEq).eqTrans
    ((app r .zero (.numeral (program (.zero 0))) (r.empty d)).eqTrans e)

def guardedRoot (r : Action n) (d w x : Term n) (i j : Nat)
    (h : ∀ {Γ : List (Formula n)}, Proof Γ (.eq
      (r.vector d (.binary arguments w (Pattern.width w i)))
      (.binary arguments w (Pattern.width w j)))) :
    Proof Δ (.eq (r.term d (root w x i)) (root w x j)) := by
  refine TreeScan.Orient.split (symbolOk w x) ?_ ?_
  · let Γ := symbolOk w x :: Δ
    have u : Proof Γ (symbolOk w x) := .logical (.premise .zero)
    exact (congr r d (RootCode.yes _ _ u)).eqTrans
      ((app r w x h).eqTrans (RootCode.yes _ _ u).symmEq)
  · let Γ := (symbolOk w x).neg :: Δ
    have u : Proof Γ (symbolOk w x).neg := .logical (.premise .zero)
    exact (congr r d (RootCode.no _ _ u)).eqTrans
      ((fixedZero r d).eqTrans (RootCode.no _ _ u).symmEq)

def rootShift (w x : Term n) (d j : Nat) (le : j ≤ d) :
    Proof Δ (.eq (Action.term .shift (.numeral j) (root w x d)) (root w x (d+1))) :=
  guardedRoot .shift (.numeral j) w x d (d+1)
    (fun {_} => (shiftVector (.numeral j) (Pattern.width w d) w).impElim (room w d j le))

def rootSubst (w x : Term n) (d j : Nat) (le : j ≤ d) (t : Term n) :
    Proof Δ (.eq (Action.term (.inst t) (.numeral j) (root w x (d+1))) (root w x d)) :=
  guardedRoot (.inst t) (.numeral j) w x (d+1) d
    (fun {_} => (substVector t (.numeral j) (Pattern.width w d) w).impElim (room w d j le))

def slotsFor (w x : Term n) : Pattern.Slots n 1 := fun d _ => root w x d

def admissible (w x : Term n) : Standard.Admissible Δ (slotsFor w x) w where
  valid d _ := RootCode.rootOk w x d
  stable := ⟨fun d j h _ => rootShift w x d j h,fun d j h _ => rootSubst w x d j h⟩

def reuse (x : Term n) (G : Ambient Δ w) {Γ : List (Formula 1)} {A : Formula 1}
    (h : Proof Γ A) : Output (Standard.language n) (slotsFor w x) G Γ A :=
  Standard.reuse (admissible w x) G h

end TimeTravelZF.Arithmetic.Certificate.Template.Root
