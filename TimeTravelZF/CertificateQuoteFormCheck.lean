import TimeTravelZF.CertificateQuoteTermCheck

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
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


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


def atomNode (m d tag x : Term n) : atoms.Case m d (cons tag x) := by
  refine atoms.dispatch 0 tag x (atoms.unpack 0 x ?_) ?_
  · intro a b Γ _ h
    have both := bothAt (Bounds.sameArity a b) h
    exact write (sameEq a b d) (tagOk 6 (pairOk (termProof m d both.conjLeft) (termProof m d both.conjRight)))
  refine atoms.dispatch 1 _ x (atoms.unpack 1 x ?_) ?_
  · intro a b Γ _ h
    have both := bothAt (Bounds.lessArity a b) h
    exact write (lessEq a b d) (tagOk 7 (pairOk (termProof m d both.conjLeft) (termProof m d both.conjRight)))
  exact atoms.impossible (zeroMask (Bounds.overflow Bounds.atomRows _ x))

def atomLocal : atoms.Local :=
  atoms.assemble (zeroMask (Bounds.nullEq Bounds.atomRows)) atomNode

def atomProof (m d : Term n) (h : Proof Δ (Bounds.valid (positive atomArity) (room m d) x)) :
    Proof Δ (ok (.binary atomP x d)) :=
  read ((atoms.prove atomLocal m d x).impElim h)

def atomRule (m d x : Term n) : forms.Case m d (cons .zero x) :=
  fun _ h => write (atomEq x d) (atomProof m d (transfer (Bounds.atomicArity x) h))

def negRule (m d x : Term n) : forms.Case m d (cons .one x) := by
  intro Γ h valid
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  exact write (negEq x d) (tagOk 8 (read (ih.impElim (transfer (Bounds.negativeArity x) valid))))

def binderRule (m d x : Term n) : forms.Case m d (cons (.numeral 3) x) := by
  intro Γ h valid
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  have inner := ih.impElim (mask _ (TreeScan.bodyLive (liveEq (Bounds.existentialArity x) (unmask valid))))
  exact write (exEq x d) (tagOk 11 (read inner))

def formNode (m d tag x : Term n) : forms.Case m d (cons tag x) := by
  refine forms.dispatch 0 tag x (atomRule m d x) ?_
  refine forms.dispatch 1 _ x (negRule m d x) ?_
  refine forms.dispatch 2 _ x (forms.unpack 2 x (fun a b =>
    TupleSyntax.binaryRule formulaArity formP tester 2 m d a b (Bounds.andArity a b)
      (combining 9 (andEq a b d)))) ?_
  refine forms.dispatch 3 _ x (binderRule m d x) ?_
  exact forms.impossible (zeroMask (Bounds.overflow Bounds.formRows _ x))

def formLocal : forms.Local :=
  forms.assemble (zeroMask (Bounds.nullEq Bounds.formRows)) formNode

def formProof (d : Term n) (h : Proof Δ (nonzeroTerm (.unary formulaArity x))) :
    Proof Δ (ok (.binary formP x d)) :=
  read ((forms.prove formLocal .zero d x).impElim (mask _ h))

def expand (h : Proof Δ (nonzeroTerm (.unary formulaArity x))) :
    Proof Δ (.eq (.unary generator x) (.binary formP x .zero)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e : Proof Δ (.eq (.unary raw x) (.binary formP x .zero)) :=
    binaryComp formP _ _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))
  have passed := (binaryComp Symbol.valid raw (constNat 1 2) xs e (constantAt 2 xs)).eqTrans (formProof .zero h)
  exact TreeScan.Orient.selectYes (v := constNat 1 (program (.zero 2))) passed e

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked