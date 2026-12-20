import TimeTravelZF.CertificateLookupAnswer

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

inductive Kind where
  | expr | vector | form

def usable (m : Term n) := expression (fst m) (snd m)
def target (m d : Term n) := room (fst m) d
def origin (m d : Term n) := Term.unary .succ (target m d)
def transform (m : Term n) (k : Kind) (x d : Term n) : Term n :=
  let r := Walk.Action.inst (snd m)
  match k with
  | .expr => r.term d x
  | .vector => r.vector d x
  | .form => r.form d x

def move (m : Term n) (k : Kind) (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v)) :
    Proof Δ (.eq (transform m k x d) (transform m k y v)) := by
  cases k with
  | expr => exact mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step) p q (.refl (snd m)))
  | vector => exact mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step) p q (.refl (snd m)))
  | form => exact mapThree (Substitution.scanWith Substitution.formulaStep) p q (.refl (snd m))

def termClaim (m d x : Term n) :=
  Formula.imp (expression (origin m d) x) (expression (target m d) (transform m .expr x d))
def argsClaim (m d x : Term n) :=
  Formula.imp (nonzeroTerm (count x (origin m d)))
    (.eq (count (transform m .vector x d) (target m d)) (count x (origin m d)))
def formClaim (m d x : Term n) :=
  Formula.imp (well (origin m d) x) (well (target m d) (transform m .form x d))
def claim (m d x : Term n) :=
  Formula.conj (termClaim m d x) (.conj (argsClaim m d x) (formClaim m d x))
def onIndex (i m : Term n) :=
  Formula.imp (usable m) (.imp (.eq (.binary Indexed.address (source i) (depth i)) i) (claim m (depth i) (source i)))
def template := onIndex (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code template)
def earlier (i m : Term n) := Formula.conj (usable m) (Prefix.below test i m)

theorem plain : QuantifierFree template :=
  .imp (.eq _ _) (.imp (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _))
    (.conj (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) (.imp (.eq _ _) (.eq _ _)))))

theorem instanceEq (i m : Term n) : template.subst (slots i m) = onIndex i m := by
  simp only [template,onIndex,Descent.source,Descent.depth,claim,room,termClaim,argsClaim,formClaim,
    expression,well,nonzeroTerm,Formula.neg,count,counted,transform,usable,origin,target,fst,snd,Walk.Action.form,
    Walk.Action.term,Walk.Action.vector,Walk.left,Walk.right,Walk.value,Walk.Action.mode,
    Walk.Action.formulaMode,Walk.parameter,Term.subst_ternary,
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
  have r := mapTwo .add (Proof.refl (Δ := Δ) (fst m)) q
  have u := r
  have r := mapOne .succ u
  have l := mapTwo Expression.valid p r
  have k := mapTwo Expression.valid (move m .expr p q) u
  have a := mapOne .rightCode (mapTwo (scan Expression.step) p r)
  have b := mapOne .rightCode (mapTwo (scan Expression.step) (move m .vector p q) u)
  have f := mapTwo Sentence.valid p r
  have g := mapTwo Sentence.valid (move m .form p q) u
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · exact (PRA.under _ k.symmEq).eqTrans ((PRA.under _ h.conjLeft).impElim
      ((PRA.under _ l).eqTrans (.logical (.premise .zero))))
  · exact (PRA.under _ b.symmEq).eqTrans (((PRA.under _ h.conjRight.conjLeft).impElim
      (liveEq (PRA.under _ a.symmEq) (.logical (.premise .zero)))).eqTrans (PRA.under _ a))
  · exact (PRA.under _ g.symmEq).eqTrans ((PRA.under _ h.conjRight.conjRight).impElim
      ((PRA.under _ f).eqTrans (.logical (.premise .zero))))

def atKey (valid : Proof Δ (usable m)) (h : Proof Δ (Prefix.holds test (WidthScan.key x d) m)) : Proof Δ (claim m d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact transport l r (((decode h).impElim valid).impElim e)

def use (h : Proof Δ (earlier i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) : Proof Δ (claim m d x) :=
  atKey h.conjLeft (Prefix.get _ h.conjRight lt)

def Case (m d x : Term n) (P : Term n → Term n → Term n → Formula n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (earlier (WidthScan.key x d) m) → Proof Γ (P m d x)

def Local := ∀ {j : Nat} (m d x : Term j), Case m d x claim

def step (r : Local) : Prefix.Step test := by
  intro j Γ i m h
  refine encode (.impIntro (.impIntro ?_))
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: usable m :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r _ _ _ (.conjIntro (.logical (.premise (.succ .zero))) (liveEq (mapTwo (Prefix.before test) v (.refl m)) (PRA.under E (PRA.under _ h))))

def run (r : Local) (m d x : Term n) (valid : Proof Δ (usable m)) : Proof Δ (claim m d x) :=
  atKey valid (Prefix.run test (step r) _ _)

end TimeTravelZF.Arithmetic.Certificate.Instancing
