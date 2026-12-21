import TimeTravelZF.CertificateWitnessTerm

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

def sameCase (l : Proof Δ (terms.output y d a)) (r : Proof Δ (terms.output y d b)) :
    Proof Δ (atoms.output y d (Translation.split .zero a b)) :=
  (equalRead true d fresh (up y) a b).eqTrans ((Template.pairMove 1 l r).eqTrans
    ((formMove (.unary .succ d) y (TupleSyntax.sameEq a b _)).eqTrans (Action.atom _ _ _ _)).symmEq)

def smallerCase (l : Proof Δ (terms.output y d a)) (r : Proof Δ (terms.output y d b)) :
    Proof Δ (atoms.output y d (Translation.split .one a b)) :=
  (lessRead true d fresh (up y) a b).eqTrans
    ((Template.pairMove 3 (Template.pairMove 1 (binMove .sub r l) (.refl zeroCode)) (.refl bottom)).eqTrans
      ((formMove (.unary .succ d) y (TupleSyntax.smallerEq a b _)).eqTrans (lessAction _ _ _ _)).symmEq)

def atomNode (m d tag x : Term n) : atoms.Case m d (cons tag x) := by
  refine atoms.dispatch 0 tag x (atoms.unpack 0 x ?_) ?_
  · intro a b Γ h ok
    have both := Bounds.splitAt (Bounds.sameArity a b) ok
    exact sameCase (termProof h.conjLeft both.conjLeft) (termProof h.conjLeft both.conjRight)
  refine atoms.dispatch 1 _ x (atoms.unpack 1 x ?_) ?_
  · intro a b Γ h ok
    have both := Bounds.splitAt (Bounds.lessArity a b) ok
    exact smallerCase (termProof h.conjLeft both.conjLeft) (termProof h.conjLeft both.conjRight)
  exact atoms.impossible (Bounds.overflow Bounds.atomRows _ x)

def atomLocal : atoms.Local :=
  atoms.assemble (Bounds.nullEq Bounds.atomRows) atomNode


def atomProof (u : Proof Δ (usable m)) (ok : Proof Δ (inAtom (scope m d) x)) :
    Proof Δ (atoms.output (tuple m) d x) :=
  (atoms.prove atomLocal d x u).impElim ok

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen