import TimeTravelZF.CertificateRouteMove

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

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}



def inside (t j x d w : Term n) :=
  Formula.conj (inForm w x) (.conj (position t d x) (covers j d x))
def pace (i j d : Term n) :=
  Formula.imp (Formula.eq j (.unary .succ d)).neg (lower d i)
def active (t j i s : Term n) :=
  Formula.conj (inside t j (head s) (proofAt s) (flagAt s)) (pace i j (proofAt s))

def positionMove {d' : Term n} (hx : Proof Δ (.eq x y)) (hd : Proof Δ (.eq d d'))
    (h : Proof Δ (position t d x)) : Proof Δ (position t d' y) := by
  have q := mapTwo Lists.drop hd (.refl t)
  have k := mapOne entries hx
  exact q.symmEq.eqTrans (h.eqTrans (mapTwo Lists.append k
    (mapTwo Lists.drop (mapOne Lists.size k) q)))

def insideMove {d' w' : Term n} (hx : Proof Δ (.eq x y)) (hd : Proof Δ (.eq d d'))
    (hw : Proof Δ (.eq w w')) (h : Proof Δ (inside t j x d w)) :
    Proof Δ (inside t j y d' w') :=
  .conjIntro (Descent.widen hw (Bounds.transport (mapOne formulaArity hx) h.conjLeft))
    (.conjIntro (positionMove hx hd h.conjRight.conjLeft)
      (.conjIntro (replaceBound (.refl _) hd h.conjRight.conjRight.conjLeft)
        (replaceBound (mapTwo .add hd (mapOne Lists.size (mapOne entries hx))) (.refl _)
          h.conjRight.conjRight.conjRight)))

def paceMove (e : Proof Δ (.eq d a)) (h : Proof Δ (pace i j d)) :
    Proof Δ (pace i j a) := by
  refine .impIntro (replaceBound (PRA.under _ e) (.refl _) ((PRA.under _ h).impElim ?_))
  exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
    (Proof.eqTrans (.logical (.premise .zero)) (mapOne .succ (PRA.under _ (PRA.under _ e)))))

def install (eq : Proof Δ (.eq s (frame x d w))) (h : Proof Δ (inside t j x d w))
    (p : Proof Δ (pace i j d)) : Proof Δ (active t j i s) := by
  have u := ((mapOne tailP eq).eqTrans (readCursor _ _ _)).symmEq
  have v := ((mapOne tailP (mapOne headP eq)).eqTrans (readProof _ _ _)).symmEq
  have z := ((mapOne headP (mapOne headP eq)).eqTrans (readFlag _ _ _)).symmEq
  exact .conjIntro (insideMove u v z h) (paceMove v p)

def grew (h : Proof Δ (lower d i)) (j : Term n) :
    Proof Δ (pace (.unary .succ i) j (descend d)) :=
  .impIntro (PRA.under _ (withinNext (incBound h)))

def passUnary (pos : Proof Δ (position t d x)) (span : Proof Δ (covers j d x))
    (h : Proof Δ (lower j (descend d))) (ok : Proof Δ (inForm w a))
    (row : Proof Δ (.eq (catalogue x) (bothSigns x (catalogue a)))) :
    Proof Δ (inside t j a (descend d) w) :=
  .conjIntro ok (.conjIntro (child pos row) (.conjIntro h
    (replaceBound (finishEq d row) (.refl _) span.conjRight)))

def pairStep (h : Proof Δ (inside t j (split (.numeral 2) l r) d w))
    (lt : Proof Δ (lower j (descend d))) (p : Proof Δ (lower d i))
    (eq : Proof Δ (.eq s (chooseChild l r d w j))) :
    Proof Δ (active t j (.unary .succ i) s) := by
  let mid := finish (descend d) l
  have valid := Bounds.splitAt (Bounds.andArity l r) h.conjLeft
  have pos := h.conjRight.conjLeft
  have hi := replaceBound (finishBinary d l r) (.refl _) h.conjRight.conjRight.conjRight
  refine casesOf (Internal.compare j mid) ?_ ?_
  · have right : Proof (lower j mid :: Δ) (lower j mid) := .logical (.premise .zero)
    have le : Proof Δ (lower mid (descend d)) := withinOf (.refl _)
    exact install ((PRA.under _ eq).eqTrans (lowFork right _ _))
      (.conjIntro (PRA.under _ valid.conjRight) (.conjIntro (PRA.under _ (rightChild pos))
        (.conjIntro right (PRA.under _ hi))))
      (.impIntro (PRA.under _ (PRA.under _ (join le (withinNext (incBound p))))))
  · have left : Proof (upper j mid :: Δ) (upper j mid) := .logical (.premise .zero)
    have bound := strictly left
    exact install ((PRA.under _ eq).eqTrans (highFork bound _ _))
      (.conjIntro (PRA.under _ valid.conjLeft) (.conjIntro (PRA.under _ (leftChild pos))
        (.conjIntro (PRA.under _ lt) bound))) (PRA.under _ (grew p j))

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode