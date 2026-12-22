import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineArityRenameEq
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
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

namespace Rename
open TreeScan.Travel.Inputs
open Script.Scan (passLive)
def flag : Program 1 := ifZero.apply₃ code (.zero 1) (constNat 1 1)
def flagEq (x : Term n) : Proof Δ (.eq (.unary flag x) (.ternary .ifZero (count x) .zero .one)) := by
  let ρ : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact ternaryComp .ifZero _ _ _ ρ (.refl _) (.equation (.zero ρ)) (constantAt 1 ρ)
def dead (e : Proof Δ (.eq (count x) .zero)) : Proof Δ (.eq (.unary flag x) .zero) :=
  (flagEq x).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
def live (h : Proof Δ (Bounds.valid flag w x)) : Proof Δ (nonzeroTerm (count x)) :=
  needLive (liveEq (flagEq _) (needLive h))
def admitAt (w : Term n) (h : Proof Δ (nonzeroTerm (count x))) : Proof Δ (Bounds.valid flag w x) :=
  Bounds.transport ((flagEq _).eqTrans (passLive (y := .one) h)).symmEq
    (scopedBy (.succNotZero _) (TreeScan.incBound (withinOf (zeroAdd w))))

def law (m d x : Term n) := Formula.eq (count (rn x d m)) (count x)
def test := law (.var (n := 3) 0) (.var 1) (.var 2)
def spec : SeedDescent.Spec := ⟨flag,Test.code test⟩
theorem plain : QuantifierFree test := .eq _ _
theorem sub (m d x : Term n) : test.subst (Scan.inputs m d x) = law m d x := by
  simp only [test,law,count,rn,Formula.subst,Term.subst_unary,Term.subst_ternary,Term.subst]
  rfl
def give (h : Proof Δ (law m d x)) : Proof Δ (spec.output m d x) := by
  rw [← sub] at h
  exact (Test.correct (Scan.inputs m d x) plain).give h
def read (h : Proof Δ (spec.output m d x)) : Proof Δ (.eq (count (rn x d m)) (count x)) := by
  change Proof Δ (law m d x)
  rw [← sub]
  exact (Test.correct (Scan.inputs m d x) plain).take h

def congrJoin (l : Proof Δ (.eq x a)) (r : Proof Δ (.eq y b)) :
    Proof Δ (.eq (joinValue x y) (joinValue a b)) :=
  mapThree .ifZero l (.refl _) (mapThree .ifZero r (.refl _)
    (mapThree .ifZero (mapTwo .sub r l) l r))
def congrBind (l : Proof Δ (.eq x a)) : Proof Δ (.eq (boundArity x) (boundArity a)) :=
  mapThree .ifZero (mapTwo .sub (.refl _) l) (mapOne .pred l) l

def nodes (m d t x : Term n) : spec.Case m d (cons t x) := by
  refine spec.dispatch 0 t x ?_ ?_
  · intro Γ _ _
    exact give ((mapOne code (step0 x d m)).eqTrans ((atom0 _).eqTrans (atom0 x).symmEq))
  refine spec.dispatch 1 _ x ?_ ?_
  · intro Γ _ _
    exact give ((mapOne code (step1 x d m)).eqTrans ((atom1 _).eqTrans (atom1 x).symmEq))
  refine spec.dispatch 2 _ x ?_ ?_
  · intro Γ _ _
    exact give ((mapOne code (step2 x d m)).eqTrans ((atom2 _).eqTrans (atom2 x).symmEq))
  refine spec.dispatch 3 _ x ?_ ?_
  · intro Γ _ _
    exact give ((mapOne code (step3 x d m)).eqTrans ((atom3 _).eqTrans (atom3 x).symmEq))
  refine spec.dispatch 4 _ x ?_ ?_
  · intro Γ _ _
    exact give ((mapOne code (step4 x d m)).eqTrans ((atom4 _).eqTrans (atom4 x).symmEq))
  refine spec.dispatch 5 _ x (spec.unpack 5 x ?_) ?_
  · intro a b Γ _ _
    exact give ((mapOne code (step5 a b d m)).eqTrans ((row a _).eqTrans (row a b).symmEq))
  refine spec.dispatch 6 _ x ?_ ?_
  · intro Γ _ _
    exact give (mapOne code (step6 x d m))
  refine spec.dispatch 7 _ x ?_ ?_
  · intro Γ _ _
    exact give (mapOne code (step7 x d m))
  refine spec.dispatch 8 _ x ?_ ?_
  · intro Γ h ok
    have ih := spec.usePrior h (WidthScan.less d (rightBound _ _))
    have inner := read (ih.impElim (admitAt _ (liveEq (neg x) (live ok))))
    exact give ((mapOne code (step8 x d m)).eqTrans
      ((neg _).eqTrans (inner.eqTrans (neg x).symmEq)))
  refine spec.dispatch 9 _ x (spec.unpack 9 x ?_) ?_
  · intro a b Γ h ok
    have z := liveEq (join a b) (live ok)
    have l := needLive z
    have r := needLive (liveEq (passLive l) z)
    have p₁ := spec.usePrior h (WidthScan.less d (Translation.lhsLt _ _ _))
    have p₂ := spec.usePrior h (WidthScan.less d (Translation.rhsLt _ _ _))
    have e := congrJoin (read (p₁.impElim (admitAt _ l))) (read (p₂.impElim (admitAt _ r)))
    exact give ((mapOne code (step9 a b d m)).eqTrans
      ((join _ _).eqTrans (e.eqTrans (join a b).symmEq)))
  refine spec.dispatch 10 _ x ?_ ?_
  · intro Γ h ok
    have ih := spec.usePrior h (WidthScan.deeper d (rightBound _ _))
    have inner := read (ih.impElim (admitAt _ (liveEq (obj x) (live ok))))
    exact give ((mapOne code (step10 x d m)).eqTrans
      ((obj _).eqTrans (inner.eqTrans (obj x).symmEq)))
  refine spec.dispatch 11 _ x ?_ ?_
  · intro Γ h ok
    have ih := spec.usePrior h (WidthScan.less d (rightBound _ _))
    have inner := read (ih.impElim (admitAt _ (TreeScan.bodyLive (liveEq (num x) (live ok)))))
    exact give ((mapOne code (step11 x d m)).eqTrans
      ((num _).eqTrans ((congrBind inner).eqTrans (num x).symmEq)))
  exact spec.impossible (dead (Bounds.overflow rows _ x))

def preserve (d k : Term n) (ok : Proof Δ (valid w x)) : Proof Δ (valid w (rn x d k)) := by
  let l : spec.Local := spec.assemble (dead (Bounds.nullEq rows)) nodes
  have e := read ((spec.prove l k d x).impElim (admitAt _ (needLive ok)))
  exact Bounds.transport e.symmEq ok

end Rename

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity
