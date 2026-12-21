import TimeTravelZF.CertificateWitnessTermSteps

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

def variableRule (m d x : Term n) : terms.Case m d (cons .zero x) :=
  fun h _ => fixRead d x h.conjLeft

def literalRule (m d x : Term n) : terms.Case m d (cons .one x) := by
  intro Γ _ ok
  exact terms.move (.refl _) (.refl _) (mapTwo .nodeCode (.refl .one) (Bounds.literalBound ok).symmEq)
    (zeroCase _ _)

def successorRule (m d x : Term n) : terms.Case m d (cons (.numeral 2) x) := by
  intro Γ h ok
  have ih := terms.usePrior h (WidthScan.less d (rightBound _ _))
  exact succCase (ih.impElim (Bounds.transport (Bounds.nextEq x) ok))

def binaryRule (c : Spec) (j : Nat) (m d x y : Term n)
    (e : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary c.ar (Translation.split (.numeral j) x y))
      (joinValue (.unary c.ar x) (.unary c.ar y))))
    (r : ∀ {Γ : List (Formula n)}, Proof Γ (c.output (tuple m) d x) →
      Proof Γ (c.output (tuple m) d y) →
      Proof Γ (c.output (tuple m) d (Translation.split (.numeral j) x y))) :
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


def termProof (u : Proof Δ (usable m)) (ok : Proof Δ (inTerm (scope m d) x)) :
    Proof Δ (terms.output (tuple m) d x) :=
  (terms.prove termLocal d x u).impElim ok

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen