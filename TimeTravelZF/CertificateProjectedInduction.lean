import TimeTravelZF.CertificateProjectedMask

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleSyntax
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}

def variableRule (m d x : Term n) : terms.Case m d (cons .zero x) :=
  fun _ _ => varCase x d (withinOf (addComm d m))

def literalRule (m d x : Term n) : terms.Case m d (cons .one x) := by
  intro Γ _ ok
  exact moveExpr (mapTwo Projected.termP (mapTwo .nodeCode (.refl .one) (needZero (liveEq (Bounds.literalEq x) (unmask ok))))
    (.refl _)) (zeroCase _ _)

def successorRule (m d x : Term n) : terms.Case m d (cons (.numeral 2) x) := by
  intro Γ h ok
  have ih := terms.usePrior h (WidthScan.less d (rightBound _ _))
  exact succCase (ih.impElim (transfer (Bounds.nextEq x) ok))

def binaryRule (p : Program 1) (tr check : Program 2) (j : Nat) (m d x y : Term n)
    (e : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary p (Translation.split (.numeral j) x y))
      (joinValue (.unary p x) (.unary p y))))
    (r : ∀ {Γ : List (Formula n)}, Proof Γ ((Spec.mk (positive p) tr check).output (room m d) d x) →
      Proof Γ ((Spec.mk (positive p) tr check).output (room m d) d y) →
      Proof Γ ((Spec.mk (positive p) tr check).output (room m d) d (Translation.split (.numeral j) x y))) :
    (Spec.mk (positive p) tr check).Case m d (Translation.split (.numeral j) x y) := by
  intro Γ h ok
  let c : Spec := ⟨positive p,tr,check⟩
  have both := bothAt e ok
  have l := c.usePrior h (WidthScan.less d (lhsLt _ _ _))
  have u := c.usePrior h (WidthScan.less d (rhsLt _ _ _))
  exact r (l.impElim both.conjLeft) (u.impElim both.conjRight)

def termNode (m d tag x : Term n) : terms.Case m d (cons tag x) := by
  refine terms.dispatch 0 tag x (variableRule m d x) ?_
  refine terms.dispatch 1 _ x (literalRule m d x) ?_
  refine terms.dispatch 2 _ x (successorRule m d x) ?_
  refine terms.dispatch 3 _ x (terms.unpack 3 x (fun a b =>
    binaryRule termArity Projected.termP Expression.valid 3 m d a b (Bounds.plusEq a b) addCase)) ?_
  refine terms.dispatch 4 _ x (terms.unpack 4 x (fun a b =>
    binaryRule termArity Projected.termP Expression.valid 4 m d a b (Bounds.timesEq a b) mulCase)) ?_
  exact terms.impossible (zeroMask (Bounds.overflow Bounds.termRows _ x))

def termLocal : terms.Local :=
  terms.assemble (zeroMask (Bounds.nullEq Bounds.termRows)) termNode

def termProof (m d : Term n) (ok : Proof Δ (Bounds.valid (positive termArity) (room m d) x)) :
    Proof Δ (termAt (room m d) d x) :=
  (terms.prove termLocal m d x).impElim ok

def atomNode (m d tag x : Term n) : atoms.Case m d (cons tag x) := by
  refine atoms.dispatch 0 tag x (atoms.unpack 0 x ?_) ?_
  · intro a b Γ _ ok
    have both := bothAt (Bounds.sameArity a b) ok
    exact sameCase (termProof m d both.conjLeft) (termProof m d both.conjRight)
  refine atoms.dispatch 1 _ x (atoms.unpack 1 x ?_) ?_
  · intro a b Γ _ ok
    have both := bothAt (Bounds.lessArity a b) ok
    exact smallerCase (termProof m d both.conjLeft) (termProof m d both.conjRight)
  exact atoms.impossible (zeroMask (Bounds.overflow Bounds.atomRows _ x))

def atomLocal : atoms.Local :=
  atoms.assemble (zeroMask (Bounds.nullEq Bounds.atomRows)) atomNode

def atomProof (m d : Term n) (ok : Proof Δ (Bounds.valid (positive atomArity) (room m d) x)) :
    Proof Δ (atomAt (room m d) d x) :=
  (atoms.prove atomLocal m d x).impElim ok

def atomRule (m d x : Term n) : forms.Case m d (cons .zero x) :=
  fun _ ok => atomCase (atomProof m d (transfer (Bounds.atomicArity x) ok))

def negRule (m d x : Term n) : forms.Case m d (cons .one x) := by
  intro Γ h ok
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  exact negCase (ih.impElim (transfer (Bounds.negativeArity x) ok))

def binderRule (m d x : Term n) : forms.Case m d (cons (.numeral 3) x) := by
  intro Γ h ok
  have ih := forms.usePrior h (WidthScan.deeper d (rightBound _ _))
  have inner := ih.impElim (mask _ (TreeScan.bodyLive (liveEq (Bounds.existentialArity x) (unmask ok))))
  exact exCase ((mapTwo Sentence.valid (.refl _) (mapOne .succ (addSucc m d).symmEq)).eqTrans inner)

def formNode (m d tag x : Term n) : forms.Case m d (cons tag x) := by
  refine forms.dispatch 0 tag x (atomRule m d x) ?_
  refine forms.dispatch 1 _ x (negRule m d x) ?_
  refine forms.dispatch 2 _ x (forms.unpack 2 x (fun a b =>
    binaryRule formulaArity Projected.formP Sentence.valid 2 m d a b (Bounds.andArity a b) andCase)) ?_
  refine forms.dispatch 3 _ x (binderRule m d x) ?_
  exact forms.impossible (zeroMask (Bounds.overflow Bounds.formRows _ x))

def formLocal : forms.Local :=
  forms.assemble (zeroMask (Bounds.nullEq Bounds.formRows)) formNode

def formProof (ok : Proof Δ (nonzeroTerm (.unary formulaArity x))) :
    Proof Δ (well (.unary .succ m) (translated x .zero)) := by
  have h := (forms.prove formLocal m .zero x).impElim
    (mask _ ok)
  exact (mapTwo Sentence.valid (.refl _) (mapOne .succ (addZero m).symmEq)).eqTrans h

end TimeTravelZF.Arithmetic.Certificate.TupleSyntax