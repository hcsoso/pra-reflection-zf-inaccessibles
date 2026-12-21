import TimeTravelZF.CertificateRouteInduction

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

namespace Plan
variable (P : Plan)



def distance (x e : Term n) :=
  Formula.eq (head (P.cursor x e)) (.binary .sub (P.seed e) (.unary Lists.size x))

theorem distanceSub (x e : Term n) :
    (P.distance (.var (n := 2) 0) (.var 1)).subst (slots x e) = P.distance x e := by
  simp only [distance,cursor,seed,head,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst,slots,Fin.cases_zero]
  rfl

def distanceNil (e : Term n) : Proof Δ (P.distance .zero e) := by
  let xs : Fin 1 → Term n := Fin.cases (P.seed e) Fin.elim0
  have i : Proof Δ (.eq (.app (.proj 0) xs) (P.seed e)) := .equation (.proj 0 xs)
  have z := constantAt (Δ := Δ) (node 0 0) xs
  have h := (mapOne tailP ((foldNil nilP (cell keyCode P.claim) (P.seed e)).eqTrans
    (pairAt i z))).eqTrans (pairFields.tailNode _ _)
  exact h.eqTrans ((mapTwo .sub (.refl _) sizeNil).eqTrans (subZero _)).symmEq

def distanceCons (x y e : Term n) (ih : Proof Δ (P.distance y e)) :
    Proof Δ (P.distance (cons x y) e) := by
  have h := (mapOne tailP ((foldCons (Δ := Δ) nilP (cell keyCode P.claim) x y (P.seed e)).eqTrans
    (cellProof P.claim x _ _))).eqTrans (pairFields.tailNode _ _)
  exact h.eqTrans ((mapOne .pred ih).eqTrans
    ((mapTwo .sub (.refl _) (sizeCons x y)).eqTrans (subSucc _ _)).symmEq)

def count (x e : Term n) : Proof Δ (P.distance x e) :=
  inductionOn P.distance (.eq _ _) P.distanceSub P.distanceNil P.distanceCons x e

def starts (xs i e : Term n) :=
  Formula.eq (P.seed e) (.binary .add i (.unary Lists.size xs))

variable {i : Term n}
def advance (h : Proof Δ (P.starts (cons x y) i e)) :
    Proof Δ (P.starts y (.unary .succ i) e) :=
  h.eqTrans ((mapTwo .add (.refl i) (sizeCons x y)).eqTrans
    ((addSucc _ _).eqTrans (succAdd _ _).symmEq))

def position (h : Proof Δ (P.starts (cons x y) i e)) :
    Proof Δ (.eq (index (P.cursor y e)) i) :=
  (mapOne .pred ((P.count y e).eqTrans
    ((mapTwo .sub (P.advance h) (.refl _)).eqTrans (cancelAdd _ _)))).eqTrans (predSucc _)

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode