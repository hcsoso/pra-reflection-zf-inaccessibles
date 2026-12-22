import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainReverseRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue extendBound slotBound scopedBy replaceBound)
open ArityProgram (termArity atomArity formulaArity)
open Bounds (inForm inTerm fitsWidth)
open Inaccessible.Induction
open TreeScan.Travel (pair fst snd)
variable {n : Nat} {Δ : List (Formula n)} {m w d v x y a b p q z : Term n}
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
set_option pp.maxSteps 100

open SeedDescent (room)
open TreeScan.Travel.Inputs (Test.code Test.correct)


namespace Signed
open Arity (signed)
open Arity.Instance (tr)
open SeedDenotation (translated atomic)
def checkAt (atom : Bool) (m d x : Term n) :=
  let raw := signed (if atom then cons .zero x else x)
  Formula.conj (valid (fst m) raw) (.eq (tr raw d) (if atom then atomic x d else translated x d))
def schema (atom : Bool) := checkAt atom (.var (n := 3) 0) (.var 1) (.var 2)
def check (atom : Bool) := TreeScan.Travel.Inputs.Test.code (schema atom)
def tests : SeedDescent.Tests := ⟨SeedDenotation.tests.term,check true,check false⟩

theorem sub (atom : Bool) (m d x : Term n) :
    (schema atom).subst (Scan.inputs m d x) = checkAt atom m d x := by
  cases atom <;> simp only [schema,checkAt,valid,Bounds.valid,fitsWidth,scopeValue,nonzeroTerm,
    tr,atomic,translated,Formula.conj,fst,Bool.false_eq_true,ite_false,ite_true,signed,cons,Formula.neg,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one] <;> rfl

def give (atom : Bool) (h : Proof Δ (checkAt atom m d x)) :
    Proof Δ (.eq (.ternary (check atom) m d x) .one) := by
  rw [← sub] at h
  exact (TreeScan.Travel.Inputs.Test.correct (Scan.inputs m d x)
    (A := schema atom) (.conj (.imp (.eq _ _) .falsum) (.eq _ _))).give h

def take {atom : Bool} (h : Proof Δ (.eq (.ternary (check atom) m d x) .one)) :
    Proof Δ (checkAt atom m d x) := by
  rw [← sub]
  exact (TreeScan.Travel.Inputs.Test.correct (Scan.inputs m d x)
    (A := schema atom) (.conj (.imp (.eq _ _) .falsum) (.eq _ _))).take h

def laws : tests.Laws where
  variableAt h := SeedDenotation.laws.variableAt h
  literal h := SeedDenotation.laws.literal h
  successor h v := SeedDenotation.laws.successor h v
  plus h l p q := SeedDenotation.laws.plus h l p q
  times h l p q := SeedDenotation.laws.times h l p q

  same := by
    intro n Γ m d x y _ _ _ _
    apply give true
    have e := Arity.eqAtom (Δ := Γ) x y
    exact .conjIntro (move e (atom (atom6 _) _))
      (((mapTwo InstanceCode.formulaP e (.refl d)).eqTrans
        (Arity.Instance.step6 x y d)).eqTrans (SeedDenotation.sameEq x y d).symmEq)
  less := by
    intro n Γ m d x y _ _ _ _
    apply give true
    have e := Arity.ltAtom (Δ := Γ) x y
    exact .conjIntro (move e (atom (atom7 _) _))
      (((mapTwo InstanceCode.formulaP e (.refl d)).eqTrans
        (Arity.Instance.step7 x y d)).eqTrans (SeedDenotation.smallerEq x y d).symmEq)
  atomic := by
    intro n Γ m d x _ h
    let p := take (atom := true) h
    exact give false (.conjIntro p.conjLeft (p.conjRight.eqTrans (SeedDenotation.atomEq x d).symmEq))
  negative := by
    intro n Γ m d x _ h
    have e := Arity.negative (Δ := Γ) x
    let p := take (atom := false) h
    exact give false (.conjIntro (move e (Bounds.transport (neg _).symmEq p.conjLeft))
      ((((mapTwo InstanceCode.formulaP e (.refl d)).eqTrans (Arity.Instance.step8 _ d)).eqTrans
        (Instantiate.tagMove 8 p.conjRight)).eqTrans (SeedDenotation.negEq x d).symmEq))
  both := by
    intro n Γ m d x y _ _ h l
    have e := Arity.both (Δ := Γ) x y
    let p := take (atom := false) h
    let q := take (atom := false) l
    exact give false (.conjIntro (move e (joinValid p.conjLeft q.conjLeft))
      ((((mapTwo InstanceCode.formulaP e (.refl d)).eqTrans (Arity.Instance.step9 _ _ d)).eqTrans
        (Instantiate.tagMove 9 (Numerics.Eval.binMove .pairCode p.conjRight q.conjRight))).eqTrans
          (SeedDenotation.andEq x y d).symmEq))
  binder := by
    intro n Γ m d x _ h
    have e := Arity.binder (Δ := Γ) x
    let p := take (atom := false) h
    exact give false (.conjIntro (move e (Bounds.transport (num _).symmEq p.conjLeft))
      ((((mapTwo InstanceCode.formulaP e (.refl d)).eqTrans (Arity.Instance.step11 _ d)).eqTrans
        (Instantiate.tagMove 11 p.conjRight)).eqTrans (SeedDenotation.exEq x d).symmEq))

def read (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (.conj (valid m (signed x)) (.eq (tr (signed x) .zero) (translated x .zero))) := by
  let h := take (atom := false) (laws.accepted .zero ok)
  exact .conjIntro (widen (pairFields.left m .zero) h.conjLeft) h.conjRight

end Signed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.ObjectRoom
