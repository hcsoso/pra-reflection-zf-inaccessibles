import TimeTravelZF.CertificateSessionMinimumSeedScannerCompile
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

def terms (w x : Term n) := Formula.imp (expression w x) (symbolOk w (out x))
def sequence (w x : Term n) := counted Symbol.step (arg x) w
def lists (w x : Term n) := Formula.imp (nonzeroTerm (count x w)) (.eq (sequence w x) (count x w))
def claim (w x : Term n) := Formula.conj (terms w x) (lists w x)
def onIndex (i : Term n) :=
  Formula.imp (.eq (.binary Indexed.address (source i) (depth i)) i) (claim (depth i) (source i))
def template := onIndex (.var (n := 2) 0)
def test := normalize (TreeScan.Travel.Inputs.Test.code template)
def earlier (i m : Term n) := Prefix.below test i m

theorem plain : QuantifierFree template :=
  .imp (.eq _ _) (.conj (.imp (.eq _ _) (.eq _ _)) (.imp (.imp (.eq _ _) .falsum) (.eq _ _)))

theorem instanceEq (i m : Term n) : template.subst (slots i m) = onIndex i := by
  simp only [template,onIndex,Descent.source,Descent.depth,claim,terms,lists,sequence,arg,out,
    expression,symbolOk,nonzeroTerm,Formula.neg,count,counted,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def encode (h : Proof Δ (onIndex i)) : Proof Δ (Prefix.holds test i m) := by
  rw [← instanceEq i m] at h
  exact give ((correct (slots i m) plain).give h)

def decode (h : Proof Δ (Prefix.holds test i m)) : Proof Δ (onIndex i) := by
  rw [← instanceEq i m]
  exact (correct (slots i m) plain).take (take h)

def seqMove (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v)) :
    Proof Δ (.eq (sequence d x) (sequence v y)) :=
  mapOne .rightCode (mapTwo (scan Symbol.step)
    (mapOne .rightCode (mapTwo (scan CompileTerm.step) p (.refl _))) q)

def transport (p : Proof Δ (.eq x y)) (q : Proof Δ (.eq d v))
    (h : Proof Δ (claim d x)) : Proof Δ (claim v y) := by
  have l := mapTwo Expression.valid p q
  have a := mapOne .rightCode (mapTwo (scan Expression.step) p q)
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · exact (PRA.under _ (mapTwo Symbol.valid (mapOne compiler p) q).symmEq).eqTrans
      ((PRA.under _ h.conjLeft).impElim ((PRA.under _ l).eqTrans assumeEq))
  · exact (PRA.under _ (seqMove p q).symmEq).eqTrans
      (((PRA.under _ h.conjRight).impElim (liveEq (PRA.under _ a.symmEq)
        (.logical (.premise .zero)))).eqTrans (PRA.under _ a))

def atKey (h : Proof Δ (Prefix.holds test (WidthScan.key x d) m)) : Proof Δ (claim d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact transport l r ((decode h).impElim e)

def use (h : Proof Δ (earlier i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) : Proof Δ (claim d x) :=
  atKey (Prefix.get _ h lt)

def Case (m d x : Term n) (P : Term n → Term n → Formula n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (earlier (WidthScan.key x d) m) → Proof Γ (P d x)

def Local := ∀ {j : Nat} (m d x : Term j), Case m d x claim

def prefixStep (r : Local) : Prefix.Step test := by
  intro j Γ i m h
  refine encode (.impIntro ?_)
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r _ _ _ (liveEq (mapTwo (Prefix.before test) v (.refl m)) (PRA.under E h))

def changeEarlier (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m)) :
    Proof Δ (earlier (WidthScan.key y d) m) :=
  liveEq (mapTwo (Prefix.before test) (Descent.keyEq d e) (.refl m)) h

end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
