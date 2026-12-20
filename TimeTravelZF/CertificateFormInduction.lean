import TimeTravelZF.CertificateTermInduction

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

def atomRule (m d x : Term n) : forms.Case m d (cons .zero x) :=
  fun _ ok => atomCase (atomProof m d (Bounds.transport (Bounds.atomicArity x) ok))

def negRule (m d x : Term n) : forms.Case m d (cons .one x) := by
  intro Γ h ok
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  exact negCase (ih.impElim (Bounds.transport (Bounds.negativeArity x) ok))

def widen (e : Proof Δ (.eq w v)) (ok : Proof Δ (inForm w x)) :
    Proof Δ (inForm v x) :=
  TreeScan.scopedBy (needLive ok)
    (TreeScan.replaceBound (mapOne .succ e) (.refl _) (TreeScan.slotBound ok))

def binderRule (m d x : Term n) : forms.Case m d (cons (.numeral 3) x) := by
  intro Γ h ok
  have ih := forms.usePrior h (WidthScan.deeper d (rightBound _ _))
  have inner := ih.impElim (widen (addSucc m d).symmEq (Bounds.childBound ok))
  exact exCase ((mapTwo Sentence.valid (.refl _) (mapOne .succ (addSucc m d).symmEq)).eqTrans inner)

def formNode (m d tag x : Term n) : forms.Case m d (cons tag x) := by
  refine forms.dispatch 0 tag x (atomRule m d x) ?_
  refine forms.dispatch 1 _ x (negRule m d x) ?_
  refine forms.dispatch 2 _ x (forms.unpack 2 x (fun a b =>
    binaryRule forms 2 m d a b (Bounds.andArity a b) andCase)) ?_
  refine forms.dispatch 3 _ x (binderRule m d x) ?_
  exact forms.impossible (Bounds.overflow Bounds.formRows _ x)

def formLocal : forms.Local :=
  forms.assemble (Bounds.nullEq Bounds.formRows) formNode

def formProof (ok : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (well (.unary .succ m) (translated x .zero)) := by
  have h := (forms.prove formLocal m .zero x).impElim
    (widen (addZero m).symmEq (Bounds.initial ok))
  exact (mapTwo Sentence.valid (.refl _) (mapOne .succ (addZero m).symmEq)).eqTrans h

end TimeTravelZF.Arithmetic.Certificate.Descent

namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open PRLogic PRA Assembly

def checkedConclusion : Proof hypotheses (well width conclusion) :=
  Descent.formProof (.logical (.premise .zero))

def compileRefutation (k : Nat) (p : Term 2) (bad : refutation k p) :
    requirement k (body k p) :=
  reduce k p checkedConclusion bad

end TimeTravelZF.Arithmetic.Certificate.Uniform