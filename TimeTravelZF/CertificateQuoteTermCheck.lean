import TimeTravelZF.CertificateQuoteForms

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


def tester := Symbol.valid.apply₂ (.proj 0 : P) (constNat 2 2)
def terms : Spec := ⟨positive termArity,termP,tester⟩
def atoms : Spec := ⟨positive atomArity,atomP,tester⟩
def forms : Spec := ⟨positive formulaArity,formP,tester⟩

def testEq (x y : Term n) :
    Proof Δ (.eq (.binary tester x y) (.binary Symbol.valid x (.numeral 2))) :=
  binaryComp Symbol.valid _ _ (slots x y) (.equation (.proj 0 _)) (constantAt 2 _)

variable {p : Program 1}
def read (h : Proof Δ ((Spec.mk p f tester).output w d x)) :
    Proof Δ (ok (.binary f x d)) :=
  (testEq _ (.unary .succ w)).symmEq.eqTrans h

def write (e : Proof Δ (.eq (.binary f x d) y)) (h : Proof Δ (ok y)) :
    Proof Δ ((Spec.mk p f tester).output w d x) :=
  (testEq _ _).eqTrans ((mapTwo Symbol.valid e (.refl _)).eqTrans h)

def combining {j : Nat} (i : Nat)
    (eq : Proof Δ (.eq (.binary f (split (.numeral j) x y) d)
      (taggedAt i (pairedAt (.binary f x d) (.binary f y d)))))
    (l : Proof Δ ((Spec.mk p f tester).output w d x))
    (r : Proof Δ ((Spec.mk p f tester).output w d y)) :
    Proof Δ ((Spec.mk p f tester).output w d (split (.numeral j) x y)) :=
  write eq (tagOk i (pairOk (read l) (read r)))

def variableRule (m d x : Term n) : terms.Case m d (cons .zero x) :=
  fun _ _ => write (varEq x d) (tagOk 0 (literalOk x))

def literalRule (m d x : Term n) : terms.Case m d (cons .one x) :=
  fun _ _ => write (litEq x d) (fixedSymbol (Source.Quote.num .zero))

def successorRule (m d x : Term n) : terms.Case m d (cons (.numeral 2) x) := by
  intro Γ h valid
  have ih := terms.usePrior h (WidthScan.less d (rightBound _ _))
  exact write (succEq x d) (tagOk 2 (read (ih.impElim (transfer (Bounds.nextEq x) valid))))

def termNode (m d tag x : Term n) : terms.Case m d (cons tag x) := by
  refine terms.dispatch 0 tag x (variableRule m d x) ?_
  refine terms.dispatch 1 _ x (literalRule m d x) ?_
  refine terms.dispatch 2 _ x (successorRule m d x) ?_
  refine terms.dispatch 3 _ x (terms.unpack 3 x (fun a b =>
    TupleSyntax.binaryRule termArity termP tester 3 m d a b (Bounds.plusEq a b)
      (combining 3 (plusEq a b d)))) ?_
  refine terms.dispatch 4 _ x (terms.unpack 4 x (fun a b =>
    TupleSyntax.binaryRule termArity termP tester 4 m d a b (Bounds.timesEq a b)
      (combining 4 (timesEq a b d)))) ?_
  exact terms.impossible (zeroMask (Bounds.overflow Bounds.termRows _ x))

def termLocal : terms.Local :=
  terms.assemble (zeroMask (Bounds.nullEq Bounds.termRows)) termNode

def termProof (m d : Term n) (h : Proof Δ (Bounds.valid (positive termArity) (room m d) x)) :
    Proof Δ (ok (.binary termP x d)) :=
  read ((terms.prove termLocal m d x).impElim h)

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked