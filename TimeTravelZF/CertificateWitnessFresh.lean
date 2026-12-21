import TimeTravelZF.CertificateWitnessLogic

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

def atomRule (m d x : Term n) : forms.Case m d (cons .zero x) :=
  fun h ok => atomCase (atomProof h.conjLeft (Bounds.transport (Bounds.atomicArity x) ok))

def negRule (m d x : Term n) : forms.Case m d (cons .one x) := by
  intro Γ h ok
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  exact negCase (ih.impElim (Bounds.transport (Bounds.negativeArity x) ok))

def binderRule (m d x : Term n) : forms.Case m d (cons (.numeral 3) x) := by
  intro Γ h ok
  have ih := forms.usePrior h (WidthScan.deeper d (rightBound _ _))
  have z := Bounds.childBound ok
  have lt := TreeScan.replaceBound (mapOne .succ (addSucc (fst m) d).symmEq)
    (.refl _) (TreeScan.slotBound z)
  exact exCase (ih.impElim (TreeScan.scopedBy (needLive z) lt))

def formNode (m d tag x : Term n) : forms.Case m d (cons tag x) := by
  refine forms.dispatch 0 tag x (atomRule m d x) ?_
  refine forms.dispatch 1 _ x (negRule m d x) ?_
  refine forms.dispatch 2 _ x (forms.unpack 2 x (fun a b =>
    binaryRule forms 2 m d a b (Bounds.andArity a b) andCase)) ?_
  refine forms.dispatch 3 _ x (binderRule m d x) ?_
  exact forms.impossible (Bounds.overflow Bounds.formRows _ x)

def formLocal : forms.Local :=
  forms.assemble (Bounds.nullEq Bounds.formRows) formNode

def formProof (h : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (forms.output y .zero a) := by
  let env := TreeScan.Travel.pair i (TreeScan.Travel.pair w y)
  have eq := pairFields.right (Γ := Δ) i (TreeScan.Travel.pair w y)
  have l := (mapOne .leftCode eq).eqTrans (pairFields.left w y)
  have r := (mapOne .rightCode eq).eqTrans (pairFields.right w y)
  have u : Proof Δ (usable env) := (mapTwo Expression.valid r l).eqTrans h
  have e := (addZero (Δ := Δ) (fst env)).eqTrans (pairFields.left _ _)
  have lt := TreeScan.replaceBound (mapOne .succ e.symmEq) (.refl _) (TreeScan.slotBound ok)
  have z := (forms.prove formLocal .zero a u).impElim (TreeScan.scopedBy (needLive ok) lt)
  exact forms.move r (.refl _) (.refl _) z

def openFresh (h : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (.eq (opened a fresh (up y)) (body a y)) :=
  (Action.instanceEq _ _).eqTrans (formProof h ok)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen