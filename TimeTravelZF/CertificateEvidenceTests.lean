import TimeTravelZF.CertificateEvidencePack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


open Walk (Action raised raisedZero substVar)
open ClaimCode
open ClaimCode.Matching (numbers linksAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth)
open Maximal (existsCode)
variable {z i : Term n}

def onNumbers (r : Action n) (h : Proof Δ (.eq (r.term d x) z)) :
    Proof Δ (.eq (r.term d (numbers x)) (numbers z)) :=
  ClaimCode.Path.unaryAction .rightCode r
    (ClaimCode.Path.unaryAction Aux.Replay.Numeric.bindings r h)

def onLinks (r : Action n) (i : Term n)
    (u : Proof Δ (.eq (r.term d x) z)) (v : Proof Δ (.eq (r.term d y) t)) :
    Proof Δ (.eq (r.form d (linksAt (numbers x) y i)) (linksAt (numbers z) t i)) :=
  (Matching.act r d _ _ _).eqTrans (mapThree Matching.tableCode (.refl _) (onNumbers r u) v)

def firstLink (z i : Term n) :
    Proof Δ (.eq (Action.form (.inst z) .one
      (linksAt (numbers (Walk.var 1)) Recover.fresh i))
      (linksAt (numbers (raised 1 z)) Recover.fresh i)) :=
  onLinks (.inst z) i (substVar 1 1 z) (substVar 0 1 z)

def secondLink (hz : Proof Δ (expression w z)) (y i : Term n) :
    Proof Δ (.eq (instanceOf (linksAt (numbers (raised 1 z)) Recover.fresh i) y)
      (linksAt (numbers z) y i)) := by
  have e := (ClaimCode.Path.Fusion.cancel y (withinSelf .zero) hz).eqTrans (raisedZero z)
  exact (Action.instanceEq _ _).eqTrans (onLinks (.inst y) i e
    ((substVar 0 0 y).eqTrans (raisedZero y)))

def testsEq (hz : Proof Δ (expression w z)) (t y a : Term n) :
    Proof Δ (.eq (atField t z y (tests a))
      (linksAt (numbers z) y (.unary Uniform.arityP a))) := by
  have frame : Proof Δ (.eq (.numeral frameBase) (numbers (Walk.var 1))) :=
    AnswerCode.exprEq (TreeScan.Env.nums (.var (n := 2) 1))
  have h := (unpackTests (Δ := Δ) false t a).eqTrans
    ((Matching.tableAt _).eqTrans (mapThree Matching.tableCode (.refl _) frame (.refl _)))
  exact (moveBoth z y h).eqTrans ((mapTwo Substitution.instantiate
    (firstLink z _) (.refl y)).eqTrans (secondLink hz y _))

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
