import TimeTravelZF.CertificateInstanceRaise
import TimeTravelZF.CertificateRecoverFormula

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

open Lifting (count)

inductive Kind where
  | expr | vector | form

/-- Both operations leave the first d variables alone. The parameter m
is arbitrary, including when it is not a well-formed term code. -/
def op (sub : Bool) (m : Term n) : Walk.Action n :=
  if sub then .inst m else .shift

def transform (sub : Bool) (k : Kind) (m x d : Term n) : Term n :=
  match k with
  | .expr => (op sub m).term d x
  | .vector => (op sub m).vector d x
  | .form => (op sub m).form d x

def move (sub : Bool) (k : Kind) (m : Term n) (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v)) :
    Proof Δ (.eq (transform sub k m x d) (transform sub k m y v)) := by
  cases sub
  · have e := mapTwo (scan Shift.step) p q
    cases k with
    | expr => exact mapOne .leftCode e
    | vector => exact mapOne .rightCode e
    | form => exact mapTwo Shift.form p q
  · have e := mapThree (Substitution.scanWith Substitution.step) p q (.refl m)
    cases k with
    | expr => exact mapOne .leftCode e
    | vector => exact mapOne .rightCode e
    | form => exact mapThree (Substitution.scanWith Substitution.formulaStep) p q (.refl m)

def termClaim (sub : Bool) (m d x : Term n) :=
  Formula.imp (expression d x) (.eq (transform sub .expr m x d) x)
def argsClaim (sub : Bool) (m d x : Term n) :=
  Formula.imp (nonzeroTerm (count x d)) (.eq (transform sub .vector m x d) x)
def formClaim (sub : Bool) (m d x : Term n) :=
  Formula.imp (well d x) (.eq (transform sub .form m x d) x)
def claim (sub : Bool) (m d x : Term n) :=
  Formula.conj ((termClaim sub) m d x) (.conj ((argsClaim sub) m d x) ((formClaim sub) m d x))
def onIndex (sub : Bool) (i m : Term n) :=
  Formula.imp (.eq (.binary Indexed.address (source i) (depth i)) i) (claim sub m (depth i) (source i))
def template (sub : Bool) := onIndex sub (.var (n := 2) 0) (.var 1)
def test (sub : Bool) := normalize (TreeScan.Travel.Inputs.Test.code (template sub))
def earlier (sub : Bool) (i m : Term n) := Prefix.below (test sub) i m

theorem plain (sub : Bool) : QuantifierFree (template sub) :=
  .imp (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _))
    (.conj (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))))

theorem instanceEq (sub : Bool) (i m : Term n) : (template sub).subst (slots i m) = onIndex sub i m := by
  cases sub <;> simp only [template,onIndex,Descent.source,Descent.depth,claim,termClaim,argsClaim,formClaim,
    expression,well,nonzeroTerm,Formula.neg,count,counted,transform,op,ite_true,ite_false,Bool.false_eq_true,Walk.Action.form,
    Walk.Action.term,Walk.Action.vector,Walk.left,Walk.right,Walk.value,Walk.Action.mode,
    Walk.Action.formulaMode,Walk.ordinary,Walk.parameter,Term.subst_ternary,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    Term.subst,slots,Fin.cases_zero]
  all_goals rfl

def encode (sub : Bool) (h : Proof Δ (onIndex sub i m)) : Proof Δ (Prefix.holds (test sub) i m) := by
  rw [← instanceEq sub] at h
  exact give ((correct (slots i m) (plain sub)).give h)
def decode (sub : Bool) (h : Proof Δ (Prefix.holds (test sub) i m)) : Proof Δ (onIndex sub i m) := by
  rw [← instanceEq sub]
  exact (correct (slots i m) (plain sub)).take (take h)

def transport (sub : Bool) (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v))
    (h : Proof Δ (claim sub m d x)) : Proof Δ (claim sub m v y) := by
  have r := q
  have l := mapTwo Expression.valid p r
  have a := mapOne .rightCode (mapTwo (scan Expression.step) p r)
  have f := mapTwo Sentence.valid p r
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · exact (PRA.under _ (move sub .expr m p q).symmEq).eqTrans
      ((((PRA.under _ h.conjLeft).impElim
        ((PRA.under _ l).eqTrans (.logical (.premise .zero))))).eqTrans (PRA.under _ p))
  · exact (PRA.under _ (move sub .vector m p q).symmEq).eqTrans
      (((PRA.under _ h.conjRight.conjLeft).impElim
        (liveEq (PRA.under _ a.symmEq) (.logical (.premise .zero)))).eqTrans (PRA.under _ p))
  · exact (PRA.under _ (move sub .form m p q).symmEq).eqTrans
      (((PRA.under _ h.conjRight.conjRight).impElim
        ((PRA.under _ f).eqTrans (.logical (.premise .zero)))).eqTrans (PRA.under _ p))

def atKey (sub : Bool) (h : Proof Δ (Prefix.holds (test sub) (WidthScan.key x d) m)) : Proof Δ (claim sub m d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact transport sub l r ((decode sub h).impElim e)

def use (sub : Bool) (h : Proof Δ (earlier sub i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) : Proof Δ (claim sub m d x) :=
  atKey sub (Prefix.get _ h lt)

def Case (sub : Bool) (m d x : Term n) (P : Term n → Term n → Term n → Formula n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (earlier sub (WidthScan.key x d) m) → Proof Γ (P m d x)

def Local (sub : Bool) := ∀ {j : Nat} (m d x : Term j), Case sub m d x (claim sub)

def step (sub : Bool) (r : (Local sub)) : Prefix.Step (test sub) := by
  intro j Γ i m h
  refine encode sub (.impIntro ?_)
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r _ _ _ (liveEq (mapTwo (Prefix.before (test sub)) v (.refl m)) (PRA.under E h))

def run (sub : Bool) (r : (Local sub)) (m d x : Term n) : Proof Δ (claim sub m d x) :=
  atKey sub (Prefix.run (test sub) (step sub r) _ _)


end TimeTravelZF.Arithmetic.Certificate.Inert