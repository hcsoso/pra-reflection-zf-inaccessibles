import TimeTravelZF.CertificateDispatch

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

def variableRule (m d x : Term n) : terms.Case m d (cons .zero x) :=
  fun _ ok => varCase d (Bounds.variableBound ok)

def literalRule (m d x : Term n) : terms.Case m d (cons .one x) := by
  intro Γ _ ok
  exact moveExpr (mapTwo Target.termP (mapTwo .nodeCode (.refl .one) (Bounds.literalBound ok))
    (.refl _)) (zeroCase _ _)

def successorRule (m d x : Term n) : terms.Case m d (cons (.numeral 2) x) := by
  intro Γ h ok
  have ih := terms.usePrior h (WidthScan.less d (rightBound _ _))
  exact succCase (ih.impElim (Bounds.transport (Bounds.nextEq x) ok))

def binaryRule (c : Spec) (j : Nat) (m d x y : Term n)
    (e : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary c.ar (Translation.split (.numeral j) x y))
      (joinValue (.unary c.ar x) (.unary c.ar y))))
    (r : ∀ {Γ : List (Formula n)}, Proof Γ (c.output (room m d) d x) →
      Proof Γ (c.output (room m d) d y) →
      Proof Γ (c.output (room m d) d (Translation.split (.numeral j) x y))) :
    c.Case m d (Translation.split (.numeral j) x y) := by
  intro Γ h ok
  have both := Bounds.splitAt e ok
  have l := c.usePrior h (WidthScan.less d (lhsLt _ _ _))
  have u := c.usePrior h (WidthScan.less d (rhsLt _ _ _))
  exact r (l.impElim both.conjLeft) (u.impElim both.conjRight)

def termNode (m d tag x : Term n) : terms.Case m d (cons tag x) := by
  refine terms.dispatch 0 tag x (variableRule m d x) ?_
  refine terms.dispatch 1 _ x (literalRule m d x) ?_
  refine terms.dispatch 2 _ x (successorRule m d x) ?_
  refine terms.dispatch 3 _ x (terms.unpack 3 x (fun a b =>
    binaryRule terms 3 m d a b (Bounds.plusEq a b) addCase)) ?_
  refine terms.dispatch 4 _ x (terms.unpack 4 x (fun a b =>
    binaryRule terms 4 m d a b (Bounds.timesEq a b) mulCase)) ?_
  exact terms.impossible (Bounds.overflow Bounds.termRows _ x)

def termLocal : terms.Local :=
  terms.assemble (Bounds.nullEq Bounds.termRows) termNode

def termProof (m d : Term n) (ok : Proof Δ (inTerm (room m d) x)) :
    Proof Δ (termAt (room m d) d x) :=
  (terms.prove termLocal m d x).impElim ok

def atomNode (m d tag x : Term n) : atoms.Case m d (cons tag x) := by
  refine atoms.dispatch 0 tag x (atoms.unpack 0 x ?_) ?_
  · intro a b Γ _ ok
    have both := Bounds.splitAt (Bounds.sameArity a b) ok
    exact sameCase (termProof m d both.conjLeft) (termProof m d both.conjRight)
  refine atoms.dispatch 1 _ x (atoms.unpack 1 x ?_) ?_
  · intro a b Γ _ ok
    have both := Bounds.splitAt (Bounds.lessArity a b) ok
    exact smallerCase (termProof m d both.conjLeft) (termProof m d both.conjRight)
  exact atoms.impossible (Bounds.overflow Bounds.atomRows _ x)

def atomLocal : atoms.Local :=
  atoms.assemble (Bounds.nullEq Bounds.atomRows) atomNode

def atomProof (m d : Term n) (ok : Proof Δ (inAtom (room m d) x)) :
    Proof Δ (atomAt (room m d) d x) :=
  (atoms.prove atomLocal m d x).impElim ok

end TimeTravelZF.Arithmetic.Certificate.Descent