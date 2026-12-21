import TimeTravelZF.CertificateRouteEnumeration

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


def extent (x : Term n) := sizeOfList (catalogue x)
def after (t d x : Term n) := drop (extent x) (drop d t)
def position (t d x : Term n) := Formula.eq (drop d t) (cat (catalogue x) (after t d x))

def place (h : Proof Δ (.eq (drop d t) (cat (catalogue x) r))) :
    Proof Δ (position t d x) :=
  h.eqTrans (mapTwo Lists.append (.refl _) ((mapTwo Lists.drop (.refl _) h).eqTrans
    (dropWidth _ _)).symmEq)

def root (x : Term n) : Proof Δ (position (catalogue x) .zero x) :=
  place (r := .zero) ((dropZero _).eqTrans
    (Proof.conjLeft (joinLaw.prove joinRules (catalogue x) .zero .zero)).symmEq)

def next (h : Proof Δ (.eq (drop d t) (cons x y))) :
    Proof Δ (.eq (drop (.unary .succ d) t) y) :=
  (dropNext d t).eqTrans ((popMap h).eqTrans (popNode _ _))

def expand (pos : Proof Δ (position t d x))
    (eq : Proof Δ (.eq (catalogue x) (bothSigns x y))) :
    Proof Δ (.eq (drop d t) (bothSigns x (cat y (after t d x)))) :=
  pos.eqTrans ((mapTwo Lists.append eq (.refl _)).eqTrans
    ((catCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (catCons _ _ _))))

def descend (d : Term n) := Term.unary .succ (.unary .succ d)

def child (pos : Proof Δ (position t d x))
    (eq : Proof Δ (.eq (catalogue x) (bothSigns x (catalogue y)))) :
    Proof Δ (position t (descend d) y) :=
  place (next (next (expand pos eq)))

def leftChild (pos : Proof Δ (position t d (split (.numeral 2) l r))) :
    Proof Δ (position t (descend d) l) :=
  place ((next (next (expand pos (binary l r)))).eqTrans
    (.conjRight (joinLaw.prove joinRules _ _ _)))

def rightChild (pos : Proof Δ (position t d (split (.numeral 2) l r))) :
    Proof Δ (position t (.binary .add (descend d) (extent l)) r) := by
  have h := (next (next (expand pos (binary l r)))).eqTrans
    (.conjRight (joinLaw.prove joinRules _ _ _))
  exact place ((TreeScan.Travel.Placement.advance _ _ _).eqTrans
    ((mapTwo Lists.drop (.refl _) h).eqTrans (dropWidth _ _)))

def focus (t j u : Term n) :=
  Formula.conj (.eq (cons u (rest (drop j t))) (drop j t)) (.eq (head u) .zero)

def focusAt (h : Proof Δ (focus t j u)) (eq : Proof Δ (.eq (drop j t) (cons x y))) :
    Proof Δ (.eq u x) :=
  (pairFields.tailNode u _).symmEq.eqTrans ((mapOne tailP (h.conjLeft.eqTrans eq)).eqTrans
    (pairFields.tailNode x y))

def excludeFront (h : Proof Δ (focus t d u)) (pos : Proof Δ (position t d x))
    (eq : Proof Δ (.eq (catalogue x) (bothSigns x y))) : Proof Δ .falsum :=
  .impElim (.succNotZero .zero) ((pairFields.tailNode .one x).symmEq.eqTrans
    ((mapOne tailP (focusAt h (expand pos eq)).symmEq).eqTrans h.conjRight))

def identify (h : Proof Δ (focus t (.unary .succ d) u)) (pos : Proof Δ (position t d x))
    (eq : Proof Δ (.eq (catalogue x) (bothSigns x y))) : Proof Δ (.eq (rest u) x) :=
  (mapOne headP (focusAt h (next (expand pos eq)))).eqTrans (pairFields.headNode _ _)

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode