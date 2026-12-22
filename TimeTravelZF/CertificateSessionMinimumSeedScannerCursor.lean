import TimeTravelZF.CertificateSessionMinimumSeedScannerCarry
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open ClaimCode.Path (vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil fst snd)
open Walk (Action)
variable {p t u r : Term n}

open TreeScan.Travel (snoc snocNil snocCons pair size)
namespace Cursor

def post (i x : Term n) := Term.binary Base.drop i x
def atHead (y : Term n) := Term.unary .leftCode (.unary .pred y)
def atTail (y : Term n) := Term.unary .rightCode (.unary .pred y)
def more : Program 3 :=
  Batch.extend.apply₂ (Program.nodeCode.apply₂ (Program.leftCode.apply₁ (Program.pred.apply₁ (Base.drop.apply₂ (.proj 0) (.proj 2)))) (.zero 3)) (.proj 1)
def pre (i x : Term n) := Term.binary (.recNat (.zero 1) more) i x

def preNil (x : Term n) : Proof Δ (.eq (pre .zero x) .zero) :=
  (recBase x (.zero 1) more).eqTrans (.equation (.zero _))

def preNext (i x : Term n) :
    Proof Δ (.eq (pre (.unary .succ i) x) (snoc (pre i x) (atHead (post i x)))) := by
  let σ := Scan.inputs i (pre i x) x
  have e := binaryComp Base.drop (.proj 0) (.proj 2) σ (Δ := Δ)
    (.equation (.proj 0 σ)) (.equation (.proj 2 σ))
  exact (recStep i x (.zero 1) more).eqTrans (binaryComp Batch.extend _ _ σ
    (binaryComp .nodeCode _ _ σ (unaryComp .leftCode _ σ (unaryComp .pred _ σ e))
      (.equation (.zero σ))) (.equation (.proj 1 σ)))

def state (i x : Term n) :=
  Formula.conj (.eq (cat (pre i x) (post i x)) x)
    (.eq (.binary .add (size (post i x)) i) (size x))

def remain (h : Proof Δ (state i x)) :
    Proof Δ (.eq (.binary .sub (size x) i) (size (post i x))) :=
  (mapTwo .sub h.conjRight.symmEq (.refl _)).eqTrans (cancelAdd _ _)

def splitPost (lt : Proof Δ (lower (size x) (.unary .succ i))) (h : Proof Δ (state i x)) :
    Proof Δ (.eq (post i x) (cons (atHead (post i x)) (atTail (post i x)))) := by
  have pos := liveEq ((remain h).symmEq.eqTrans (posDiff lt)).symmEq (.succNotZero _)
  refine (PairRange.nonempty ?_).symmEq
  exact .impIntro ((PRA.under _ pos).impElim
    ((mapOne Lists.size assumeEq).eqTrans sizeNil))

def advance (lt : Proof Δ (lower (size x) (.unary .succ i))) (h : Proof Δ (state i x)) :
    Proof Δ (state (.unary .succ i) x) := by
  have e := splitPost lt h
  have z := suffixNext (i := i) (g := x) e
  have q := (mapOne Lists.size e).eqTrans (sizeCons _ _)
  exact .conjIntro ((mapTwo Lists.append (preNext i x) z).eqTrans
    ((rotate _ _ _).eqTrans ((mapTwo Lists.append (.refl _) e.symmEq).eqTrans h.conjLeft)))
    ((mapTwo .add (mapOne Lists.size z) (.refl _)).eqTrans ((addSucc _ _).eqTrans
      ((succAdd _ _).symmEq.eqTrans ((mapTwo .add q.symmEq (.refl _)).eqTrans h.conjRight))))

def atEnd (h : Proof Δ (state (size x) x)) : Proof Δ (.eq (post (size x) x) .zero) := by
  have z := (remain h).symmEq.eqTrans ((mapTwo .sub (.refl _) (addZero _).symmEq).eqTrans (subBound _ _))
  refine TreeScan.Orient.split (.eq (post (size x) x) .zero) assumeEq ?_
  let H := nonzeroTerm (post (size x) x)
  have e := PairRange.nonempty (Δ := H :: Δ) (x := post (size x) x) (.logical (.premise .zero))
  have l := (sizeCons _ _).symmEq.eqTrans ((mapOne Lists.size e).eqTrans (PRA.under _ z))
  exact .absurd ((Proof.succNotZero _).impElim l)
end Cursor
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
