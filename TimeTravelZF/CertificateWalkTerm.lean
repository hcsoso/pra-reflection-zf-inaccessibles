import TimeTravelZF.CertificateWalkParts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Walk
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {x y z d v a b t : Term n} {f g : Program 2}

inductive Action (n : Nat) where
  | shift
  | inst (t : Term n)

namespace Action
def mode : Action n → Mode n
  | .shift => ordinary
  | .inst t => parameter t

def term (r : Action n) (d x : Term n) := left r.mode x d
def vector (r : Action n) (d x : Term n) := right r.mode x d

def readVector (r : Action n) (h : Proof Δ (here r.mode x d Shift.vectorP a)) :
    Proof Δ (.eq (r.vector d x) a) := by
  match r with
  | .shift => exact vectorRead h
  | .inst t => exact vectorParam h

def empty (r : Action n) (d : Term n) : Proof Δ (.eq (r.vector d .zero) .zero) :=
  r.readVector (vectorNil _ _)

def link (r : Action n) (d x y : Term n) :
    Proof Δ (.eq (r.vector d (cons x y)) (cons (r.term d x) (r.vector d y))) :=
  r.readVector (vectorCons _ _ _ _)

def args {m : Nat} (r : Action n) (d : Term n) (xs ys : Fin m → Term n)
    (h : ∀ i, Proof Δ (.eq (r.term d (xs i)) (ys i))) :
    Proof Δ (.eq (r.vector d (Pattern.args xs)) (Pattern.args ys)) := by
  match m with
  | 0 => exact r.empty d
  | m+1 =>
    exact (r.link _ _ _).eqTrans (mapTwo .nodeCode (h 0)
      (args r d (fun i : Fin m => xs i.succ) (fun i => ys i.succ) (fun i => h i.succ)))

def application (r : Action n) (a b x d : Term n) :
    Proof Δ (.eq (r.term d (appCode a b x)) (appCode a b (r.vector d x))) := by
  let z := appCode a b x
  match r with
  | .shift =>
    have h := MP.left (source (Δ := Δ) ordinary z d)
    exact (shiftOpen z d).eqTrans
      (takeSucc _ _ _ _ (i := .zero) h (pass ordinary a b x d))
  | .inst t =>
    have h := lift (MP.left (source (Δ := Δ) (parameter t) z d))
    exact (substOpen z d t).eqTrans
      (takeSucc _ _ _ _ (i := .zero) h (lift (pass (parameter t) a b x d)))

def app {m : Nat} (r : Action n) (d a b : Term n) (xs ys : Fin m → Term n)
    (h : ∀ i, Proof Δ (.eq (r.term d (xs i)) (ys i))) :
    Proof Δ (.eq (r.term d (appCode a b (Pattern.args xs))) (appCode a b (Pattern.args ys))) :=
  (r.application _ _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (r.args d xs ys h))))

def shiftTerm (d x : Term n) :
    Proof Δ (.eq (.binary Shift.expr x d) (Action.term .shift d x)) :=
  unaryComp .leftCode _ (slots x d) (.refl _)

def substTerm (t d x : Term n) :
    Proof Δ (.eq (.ternary Substitution.expr x d t) (Action.term (.inst t) d x)) :=
  unaryComp .leftCode _ (Scan.inputs x d t) (.refl _)

end Action

variable {m i j : Nat} {xs : Fin m → Term n} {u v₁ l k : Program m}
def lessYes (lt : i < j) (p : Proof Δ (.eq (.app u xs) (.numeral i)))
    (q : Proof Δ (.eq (.app v₁ xs) (.numeral j))) (h : Proof Δ (.eq (.app l xs) a)) :
    Proof Δ (.eq (.app (ifLt u v₁ l k) xs) a) := by
  have e := (binaryComp .sub _ _ xs q p).eqTrans (subtract j i)
  rw [show j-i = (j-i-1)+1 by omega] at e
  exact takeSucc _ _ _ xs (i := .numeral (j-i-1)) e h

def lessNo (le : j ≤ i) (p : Proof Δ (.eq (.app u xs) (.numeral i)))
    (q : Proof Δ (.eq (.app v₁ xs) (.numeral j))) (h : Proof Δ (.eq (.app k xs) a)) :
    Proof Δ (.eq (.app (ifLt u v₁ l k) xs) a) := by
  have e := (binaryComp .sub _ _ xs q p).eqTrans (subtract j i)
  rw [Nat.sub_eq_zero_of_le le] at e
  exact takeZero _ _ _ xs e h

end TimeTravelZF.Arithmetic.Certificate.Walk
