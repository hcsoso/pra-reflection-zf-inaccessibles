import TimeTravelZF.CheckFormula
import TimeTravelZF.CertificatePrefix

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descent
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

def normalize (p : Program 2) := ifOne p (constNat 2 1) (.zero 2)
def give {p : Program 2} (h : Proof Δ (.eq (.binary p i m) .one)) :
    Proof Δ (Prefix.holds (normalize p) i m) :=
  liveEq (TreeScan.Orient.selectYes (v := .zero 2) (xs := slots i m) (p := p) h
    (constantAt 1 _)).symmEq (.succNotZero .zero)
def take {p : Program 2} (h : Proof Δ (Prefix.holds (normalize p) i m)) :
    Proof Δ (.eq (.binary p i m) .one) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd (.impElim (PRA.under _ h) ?_)))
  exact TreeScan.Orient.selectNo (xs := slots i m) (p := p) (u := constNat 2 1)
    (.logical (.premise .zero)) (.equation (.zero _))

structure Spec where
  ar : Program 1
  tr : Program 2
  check : Program 2

def terms : Spec := ⟨termArity, Target.termP, Expression.valid⟩
def forms : Spec := ⟨formulaArity, Target.formP, Sentence.valid⟩

def source (i : Term n) := Term.unary .leftCode i
def depth (i : Term n) :=
  Term.binary .sub (.binary .sub (.unary .rightCode i) (source i)) (source i)
def room (m d : Term n) := Term.binary .add m d

namespace Spec
variable (c : Spec)

def output (w d x : Term n) :=
  Formula.eq (.binary c.check (.binary c.tr x d) (.unary .succ w)) .one
def claim (m d x : Term n) :=
  Formula.imp (Bounds.valid c.ar (room m d) x) (c.output (room m d) d x)
def onIndex (i m : Term n) :=
  Formula.imp (.eq (.binary Indexed.address (source i) (depth i)) i)
    (c.claim m (depth i) (source i))
def template := c.onIndex (.var (n := 2) 0) (.var 1)
def test := normalize (TreeScan.Travel.Inputs.Test.code c.template)
def prior (i m : Term n) := Prefix.below c.test i m

theorem plain : QuantifierFree c.template :=
  .imp (.eq _ _) (.imp (.imp (.eq _ _) .falsum) (.eq _ _))

theorem instanceEq (i m : Term n) :
    c.template.subst (slots i m) = c.onIndex i m := by
  simp only [template,onIndex,source,depth,claim,room,output,Bounds.valid,Bounds.fitsWidth,
    nonzeroTerm,Formula.neg,scopeValue,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,slots,Fin.cases_zero]
  rfl

def encode (h : Proof Δ (c.onIndex i m)) : Proof Δ (Prefix.holds c.test i m) := by
  rw [← c.instanceEq] at h
  exact give ((correct (slots i m) c.plain).give h)
def decode (h : Proof Δ (Prefix.holds c.test i m)) : Proof Δ (c.onIndex i m) := by
  rw [← c.instanceEq]
  exact (correct (slots i m) c.plain).take (take h)

def transfer (ex : Proof Δ (.eq x y)) (ed : Proof Δ (.eq d v))
    (h : Proof Δ (c.claim m d x)) : Proof Δ (c.claim m v y) := by
  have e := mapTwo .add (.refl m) ed
  refine .impIntro ?_
  have u : Proof (Bounds.valid c.ar (room m v) y :: Δ)
      (Bounds.valid c.ar (room m v) y) := .logical (.premise .zero)
  have r := Bounds.transport (mapOne c.ar (PRA.under _ ex.symmEq)) u
  have z := (PRA.under _ h).impElim (TreeScan.scopedBy (needLive r)
    (TreeScan.replaceBound (mapOne .succ (PRA.under _ e.symmEq)) (.refl _) (TreeScan.slotBound r)))
  exact (PRA.under _ (mapTwo c.check (mapTwo c.tr ex.symmEq ed.symmEq)
    (mapOne .succ e.symmEq))).eqTrans z

def atKey (h : Proof Δ (Prefix.holds c.test (WidthScan.key x d) m)) :
    Proof Δ (c.claim m d x) := by
  have l := pairFields.left (Γ := Δ) x (WidthScan.reserve x d)
  have r := WidthScan.extract (Δ := Δ) x d
  have e := (mapTwo Indexed.address l r).eqTrans (addressEq x d)
  exact c.transfer l r ((c.decode h).impElim e)

def usePrior (h : Proof Δ (c.prior i m))
    (lt : Proof Δ (lower i (.unary .succ (WidthScan.key x d)))) :
    Proof Δ (c.claim m d x) :=
  c.atKey (Prefix.get _ h lt)

def Local := ∀ {j : Nat} {Γ : List (Formula j)} {m d x : Term j},
    Proof Γ (c.prior (WidthScan.key x d) m) → Proof Γ (c.claim m d x)

def step (r : c.Local) : Prefix.Step c.test := by
  intro j Γ i m h
  refine c.encode (.impIntro ?_)
  let E := Formula.eq (.binary Indexed.address (source i) (depth i)) i
  have e : Proof (E :: Γ) E := .logical (.premise .zero)
  have v := e.symmEq.eqTrans (addressEq (source i) (depth i))
  exact r (liveEq (mapTwo (Prefix.before c.test) v (.refl m)) (PRA.under E h))

def prove (r : c.Local) (m d x : Term n) : Proof Δ (c.claim m d x) :=
  c.atKey (Prefix.run c.test (c.step r) _ _)

end Spec
end TimeTravelZF.Arithmetic.Certificate.Descent