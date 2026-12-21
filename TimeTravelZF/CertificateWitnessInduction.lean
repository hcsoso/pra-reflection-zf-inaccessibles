import TimeTravelZF.CertificateWitnessAction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

open TreeScan.Travel (fst snd pair)
open Walk (Action)
open Recover (fresh)
open Descent (room normalize give take source depth bump bumpNext bumpZero keyEq)

namespace Spec
variable (c : Spec)
def claim (m d x : Term n) :=
  Formula.imp (Bounds.valid c.ar (scope m d) x) (c.output (tuple m) d x)
def onIndex (i m : Term n) :=
  Formula.imp (usable m) (.imp (.eq (.binary Indexed.address (source i) (depth i)) i)
    (c.claim m (depth i) (source i)))
def template := c.onIndex (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code c.template)
def prior (i m : Term n) := Formula.conj (usable m) (Prefix.below c.test i m)

theorem plain : QuantifierFree c.template :=
  .imp (.eq _ _) (.imp (.eq _ _) (.imp (.imp (.eq _ _) .falsum) (.eq _ _)))

theorem instanceEq (i m : Term n) :
    c.template.subst (slots i m) = c.onIndex i m := by
  cases c with
  | mk ar tr logical =>
    cases logical <;> simp only [template,onIndex,Descent.source,Descent.depth,claim,Descent.room,scope,tuple,fst,snd,
    usable,expression,output,actual,readAt,act,up,fresh,cons,Action.term,Action.form,Action.mode,
    Action.formulaMode,Walk.left,Walk.parameter,Walk.value,ite_true,ite_false,Bool.false_eq_true,Bounds.valid,Bounds.fitsWidth,
    nonzeroTerm,Formula.neg,scopeValue,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,slots,Fin.cases_zero] <;> rfl

def encode (h : Proof Δ (c.onIndex i m)) : Proof Δ (Prefix.holds c.test i m) := by
  rw [← c.instanceEq] at h
  exact give ((TreeScan.Travel.Inputs.Test.correct (slots i m) c.plain).give h)
def decode (h : Proof Δ (Prefix.holds c.test i m)) : Proof Δ (c.onIndex i m) := by
  rw [← c.instanceEq]
  exact (TreeScan.Travel.Inputs.Test.correct (slots i m) c.plain).take (take h)

def transfer (ex : Proof Δ (.eq x y)) (ed : Proof Δ (.eq d v))
    (h : Proof Δ (c.claim m d x)) : Proof Δ (c.claim m v y) := by
  have e := mapTwo .add (.refl (fst m)) ed
  refine .impIntro ?_
  have u : Proof (Bounds.valid c.ar (scope m v) y :: Δ)
      (Bounds.valid c.ar (scope m v) y) := .logical (.premise .zero)
  have r := Bounds.transport (mapOne c.ar (PRA.under _ ex.symmEq)) u
  have z := (PRA.under _ h).impElim (TreeScan.scopedBy (needLive r)
    (TreeScan.replaceBound (mapOne .succ (PRA.under _ e.symmEq)) (.refl _) (TreeScan.slotBound r)))
  exact c.move (.refl _) (PRA.under _ ed) (PRA.under _ ex) z

def atKey (u : Proof Δ (usable m)) (h : Proof Δ (Prefix.holds c.test (WidthScan.key x d) m)) :
    Proof Δ (c.claim m d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact c.transfer l r (((c.decode h).impElim u).impElim e)

def usePrior (h : Proof Δ (c.prior i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) :
    Proof Δ (c.claim m d x) :=
  c.atKey h.conjLeft (Prefix.get _ h.conjRight lt)

def Local := ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (c.prior (WidthScan.key x d) m) → Proof Γ (c.claim m d x)

def step (r : c.Local) : Prefix.Step c.test := by
  intro j Γ i m h
  refine c.encode (.impIntro (.impIntro ?_))
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: usable m :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r (.conjIntro (.logical (.premise (.succ .zero))) (liveEq (mapTwo (Prefix.before c.test) v (.refl m)) (PRA.under E (PRA.under _ h))))

def prove (r : c.Local) (d x : Term n) (u : Proof Δ (usable m)) : Proof Δ (c.claim m d x) :=
  c.atKey u (Prefix.run c.test (c.step r) _ _)

end Spec

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen