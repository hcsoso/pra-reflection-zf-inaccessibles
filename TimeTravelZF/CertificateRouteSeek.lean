import TimeTravelZF.CertificateRouteExit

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



open TreeScan.Orient (selectYes selectNo)
def scanFlag : Program 3 :=
  headP.apply₁ (headP.apply₁ (P.machine.apply₂ (lhs (.proj 1)) (.proj 2)))
def seekStep : Program 3 :=
  nodeCode.apply₂ (nodeCode.apply₂ (.proj 0) (lhs (.proj 1)))
    (ifOne P.scanFlag (.zero 3) (succ.apply₁ (rhs (.proj 1))))
def seekBase := nodeCode.apply₂ (.zero 1) (.zero 1)
def seek (x e : Term n) := Term.binary (Lists.fold seekBase P.seekStep) x e
def offset (x e : Term n) := rest (P.seek x e)
def remaining (x e : Term n) := Term.binary Lists.drop (P.offset x e) x
def seekArgs (x y e : Term n) : Fin 3 → Term n :=
  Fin.cases x (Fin.cases (P.seek y e) (Fin.cases e Fin.elim0))

def priorCell (x y e : Term n) :
    Proof Δ (.eq (.app (.proj 1) (P.seekArgs x y e)) (P.seek y e)) :=
  .equation (.proj 1 _)

def testTail (x : Term n) (h : Proof Δ (.eq (head (P.seek y e)) y)) :
    Proof Δ (.eq (.app P.scanFlag (P.seekArgs x y e)) (flagAt (P.run y e))) := by
  let σ := P.seekArgs x y e
  have v : Proof Δ (.eq (.app (.proj 2) σ) e) := .equation (.proj 2 σ)
  exact unaryComp headP _ σ (unaryComp headP _ σ
    (binaryComp P.machine _ _ σ ((unaryComp tailP _ σ (P.priorCell x y e)).eqTrans h) v))

def seekNil (e : Term n) : Proof Δ (.eq (head (P.seek .zero e)) .zero) := by
  let σ : Fin 1 → Term n := Fin.cases e Fin.elim0
  have z : Proof Δ (.eq (.app (.zero 1) σ) .zero) := .equation (.zero σ)
  exact (mapOne tailP ((foldNil seekBase P.seekStep e).eqTrans
    (pairAt z z))).eqTrans (pairFields.tailNode _ _)

def seekCons (x : Term n) (h : Proof Δ (.eq (head (P.seek y e)) y)) :
    Proof Δ (.eq (head (P.seek (cons x y) e)) (cons x y)) := by
  let σ := P.seekArgs x y e
  have v : Proof Δ (.eq (.app (.proj 0) σ) x) := .equation (.proj 0 σ)
  have k := pairAt v ((unaryComp tailP _ σ (P.priorCell x y e)).eqTrans h)
  let b := ifOne P.scanFlag (.zero 3) (succ.apply₁ (rhs (.proj 1)))
  exact (mapOne tailP ((foldCons seekBase P.seekStep x y e).eqTrans
    (pairAt k (.refl (.app b σ))))).eqTrans (pairFields.tailNode _ _)

def offsetEq {i : Term n} (h : Proof Δ (.eq
    (.app (ifOne P.scanFlag (.zero 3) (succ.apply₁ (rhs (.proj 1)))) (P.seekArgs x y e)) i)) :
    Proof Δ (.eq (P.offset (cons x y) e) i) := by
  let v := nodeCode.apply₂ (.proj 0 : Program 3) (lhs (.proj 1))
  exact (mapOne headP ((foldCons seekBase P.seekStep x y e).eqTrans
    (pairAt (.refl (.app v (P.seekArgs x y e))) h))).eqTrans (pairFields.headNode _ _)

def atFront (x : Term n) (h : Proof Δ (.eq (head (P.seek y e)) y))
    (ok : Proof Δ (P.accepts y e)) : Proof Δ (.eq (P.offset (cons x y) e) .zero) :=
  P.offsetEq (selectYes ((P.testTail x h).eqTrans ok) (.equation (.zero _)))

def later (x : Term n) (h : Proof Δ (.eq (head (P.seek y e)) y))
    (no : Proof Δ (P.accepts y e).neg) :
    Proof Δ (.eq (P.offset (cons x y) e) (.unary .succ (P.offset y e))) := by
  have q := P.testTail x h
  have miss : Proof Δ (Formula.eq (.app P.scanFlag (P.seekArgs x y e)) .one).neg :=
    .impIntro ((PRA.under _ no).impElim ((PRA.under _ q.symmEq).eqTrans (.logical (.premise .zero))))
  exact P.offsetEq (selectNo miss (unaryComp .succ _ _
    (unaryComp headP _ _ (P.priorCell x y e))))

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode