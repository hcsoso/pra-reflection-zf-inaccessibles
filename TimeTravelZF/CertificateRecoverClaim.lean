import TimeTravelZF.CertificateLiftAmbient

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Recover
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

def fresh : Term n := cons .zero .zero

def transform (k : Kind) (x d : Term n) : Term n :=
  let r := Walk.Action.inst (fresh (n := n))
  match k with
  | .expr => r.term d (Walk.Action.term .shift (.unary .succ d) x)
  | .vector => r.vector d (Walk.Action.vector .shift (.unary .succ d) x)
  | .form => r.form d (Walk.Action.form .shift (.unary .succ d) x)

def move (k : Kind) (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v)) :
    Proof Δ (.eq (transform k x d) (transform k y v)) := by
  have e := mapTwo (scan Shift.step) p (mapOne .succ q)
  cases k with
  | expr => exact mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step)
      (mapOne .leftCode e) q (.refl fresh))
  | vector => exact mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step)
      (mapOne .rightCode e) q (.refl fresh))
  | form =>
    exact mapThree (Substitution.scanWith Substitution.formulaStep)
      (mapTwo Shift.form p (mapOne .succ q)) q (.refl fresh)

def termClaim (m d x : Term n) :=
  Formula.imp (expression (room m d) x) (.eq (transform .expr x d) x)
def argsClaim (m d x : Term n) :=
  Formula.imp (nonzeroTerm (count x (room m d))) (.eq (transform .vector x d) x)
def formClaim (m d x : Term n) :=
  Formula.imp (well (room m d) x) (.eq (transform .form x d) x)
def claim (m d x : Term n) :=
  Formula.conj (termClaim m d x) (.conj (argsClaim m d x) (formClaim m d x))
def onIndex (i m : Term n) :=
  Formula.imp (.eq (.binary Indexed.address (source i) (depth i)) i) (claim m (depth i) (source i))
def template := onIndex (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code template)
def earlier (i m : Term n) := Prefix.below test i m

theorem plain : QuantifierFree template :=
  .imp (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _))
    (.conj (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))))

theorem instanceEq (i m : Term n) : template.subst (slots i m) = onIndex i m := by
  simp only [template,onIndex,Descent.source,Descent.depth,claim,room,termClaim,argsClaim,formClaim,
    expression,well,nonzeroTerm,Formula.neg,count,counted,transform,fresh,cons,Walk.Action.form,
    Walk.Action.term,Walk.Action.vector,Walk.left,Walk.right,Walk.value,Walk.Action.mode,
    Walk.Action.formulaMode,Walk.ordinary,Walk.parameter,Term.subst_ternary,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    Term.subst,slots,Fin.cases_zero]
  rfl

def encode (h : Proof Δ (onIndex i m)) : Proof Δ (Prefix.holds test i m) := by
  rw [← instanceEq] at h
  exact give ((correct (slots i m) plain).give h)
def decode (h : Proof Δ (Prefix.holds test i m)) : Proof Δ (onIndex i m) := by
  rw [← instanceEq]
  exact (correct (slots i m) plain).take (take h)

def transport (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v))
    (h : Proof Δ (claim m d x)) : Proof Δ (claim m v y) := by
  have r := mapTwo .add (Proof.refl (Δ := Δ) m) q
  have l := mapTwo Expression.valid p r
  have a := mapOne .rightCode (mapTwo (scan Expression.step) p r)
  have f := mapTwo Sentence.valid p r
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · exact (PRA.under _ (move .expr p q).symmEq).eqTrans
      ((((PRA.under _ h.conjLeft).impElim
        ((PRA.under _ l).eqTrans (.logical (.premise .zero))))).eqTrans (PRA.under _ p))
  · exact (PRA.under _ (move .vector p q).symmEq).eqTrans
      (((PRA.under _ h.conjRight.conjLeft).impElim
        (liveEq (PRA.under _ a.symmEq) (.logical (.premise .zero)))).eqTrans (PRA.under _ p))
  · exact (PRA.under _ (move .form p q).symmEq).eqTrans
      (((PRA.under _ h.conjRight.conjRight).impElim
        ((PRA.under _ f).eqTrans (.logical (.premise .zero)))).eqTrans (PRA.under _ p))

def atKey (h : Proof Δ (Prefix.holds test (WidthScan.key x d) m)) : Proof Δ (claim m d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact transport l r ((decode h).impElim e)

def use (h : Proof Δ (earlier i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) : Proof Δ (claim m d x) :=
  atKey (Prefix.get _ h lt)

def Case (m d x : Term n) (P : Term n → Term n → Term n → Formula n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (earlier (WidthScan.key x d) m) → Proof Γ (P m d x)

def Local := ∀ {j : Nat} (m d x : Term j), Case m d x claim

def step (r : Local) : Prefix.Step test := by
  intro j Γ i m h
  refine encode (.impIntro ?_)
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r _ _ _ (liveEq (mapTwo (Prefix.before test) v (.refl m)) (PRA.under E h))

def run (r : Local) (m d x : Term n) : Proof Δ (claim m d x) :=
  atKey (Prefix.run test (step r) _ _)


end TimeTravelZF.Arithmetic.Certificate.Recover
