import TimeTravelZF.CertificateRouteSegment

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)


def plus (x y : Term n) := Term.binary .add x y
def finish (d x : Term n) := plus d (extent x)
def covers (j d x : Term n) :=
  Formula.conj (lower j d) (lower (finish d x) (.unary .succ j))

def sizePair (x y : Term n) :
    Proof Δ (.eq (sizeOfList (bothSigns x y)) (descend (sizeOfList y))) :=
  (sizeCons _ _).eqTrans (mapOne .succ (sizeCons _ _))

def finishEq (d : Term n) (eq : Proof Δ (.eq (catalogue x) (bothSigns x y))) :
    Proof Δ (.eq (finish d x) (plus (descend d) (sizeOfList y))) := by
  have h := (mapOne Lists.size eq).eqTrans (sizePair _ _)
  exact (mapTwo .add (.refl d) h).eqTrans ((addSucc _ _).eqTrans
    ((mapOne .succ (addSucc _ _)).eqTrans ((succAdd _ _).eqTrans
      (mapOne .succ (succAdd _ _))).symmEq))

def finishAtom (d x : Term n) : Proof Δ (.eq (finish d (cons .zero x)) (descend d)) :=
  (finishEq d (atom x)).eqTrans ((mapTwo .add (.refl _) sizeNil).eqTrans (addZero _))

def finishBinary (d l r : Term n) :
    Proof Δ (.eq (finish d (split (.numeral 2) l r))
      (finish (finish (descend d) l) r)) := by
  have h := ((sizeLaw (.zero 2)).prove (Δ := Δ) (sizeRules _) (catalogue l)
    (catalogue r) .zero).conjLeft
  exact (finishEq d (binary l r)).eqTrans
    ((mapTwo .add (.refl _) h).eqTrans (addAssoc _ _ _).symmEq)

def strictly {a b : Term n} (h : Proof Δ (upper a b)) :
    Proof Δ (lower b (.unary .succ a)) :=
  withinOf ((succAdd _ _).eqTrans ((addSucc _ _).symmEq.eqTrans h))

def join {a b c : Term n} (h : Proof Δ (lower a b)) (k : Proof Δ (lower b c)) :
    Proof Δ (lower a c) :=
  withinOf ((addAssoc c (.binary .sub b c) (.binary .sub a b)).symmEq.eqTrans
    ((mapTwo .add k (.refl _)).eqTrans h))

def impossible (h : Proof Δ (lower x y)) (k : Proof Δ (lower y (.unary .succ x))) :
    Proof Δ .falsum :=
  .impElim (diffLive (join h k)) (diffSelf x)

def increase (h : Proof Δ (lower j d)) (ne : Proof Δ (Formula.eq j d).neg) :
    Proof Δ (lower j (.unary .succ d)) := by
  let v := Term.binary .sub j d
  refine casesOf (zeroCases v) ?_ ?_
  · have z : Proof (Formula.eq v .zero :: Δ) (.eq v .zero) := .logical (.premise .zero)
    exact .absurd ((PRA.under _ ne).impElim
      ((PRA.under _ h.symmEq).eqTrans ((mapTwo .add (.refl _) z).eqTrans (addZero _))))
  · have s : Proof (Formula.eq v (.unary .succ (.unary .pred v)) :: Δ)
        (.eq v (.unary .succ (.unary .pred v))) := .logical (.premise .zero)
    exact withinOf ((succAdd _ _).eqTrans ((addSucc _ _).symmEq.eqTrans
      ((mapTwo .add (.refl d) s.symmEq).eqTrans (PRA.under _ h))))

def passPair (h : Proof Δ (focus t j u)) (pos : Proof Δ (position t d x))
    (span : Proof Δ (covers j d x)) (eq : Proof Δ (.eq (catalogue x) (bothSigns x y)))
    (ne : Proof Δ (Formula.eq j (.unary .succ d)).neg) :
    Proof Δ (lower j (descend d)) := by
  refine increase (increase span.conjLeft (.impIntro ?_)) ne
  have e : Proof (Formula.eq j d :: Δ) (.eq j d) := .logical (.premise .zero)
  have v := mapTwo Lists.drop e (.refl t)
  have q := (mapTwo .nodeCode (.refl u) (mapOne headP v.symmEq)).eqTrans
    ((PRA.under _ h.conjLeft).eqTrans v)
  exact excludeFront (.conjIntro q (PRA.under _ h.conjRight)) (PRA.under _ pos) (PRA.under _ eq)

def rootRange {P : Plan} (f : Proof Δ (P.fault (catalogue x) e))
    (h : Proof Δ (P.witness (catalogue x) e)) :
    Proof Δ (covers (P.offset (catalogue x) e) .zero x) := by
  let j := P.offset (catalogue x) e
  have sz := (mapOne Lists.size h.conjLeft.symmEq).eqTrans (sizeCons _ _)
  have q := (zeroAdd _).eqTrans (f.conjLeft.eqTrans (mapTwo .add (.refl j) sz))
  exact .conjIntro (withinOf (zeroAdd _))
    (withinOf ((succAdd _ _).eqTrans ((addSucc _ _).symmEq.eqTrans q.symmEq)))

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode