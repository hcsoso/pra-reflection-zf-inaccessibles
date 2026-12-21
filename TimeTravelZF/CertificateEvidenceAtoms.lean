import TimeTravelZF.CertificateEvidenceTests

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

open Template.Standard (copyExpr)
open ClaimCode.Path.ArithmeticRead (direct)
open SourceProgram (value)

def triple (t z a : Term n) : Fin 3 → Term n :=
  Fin.cases t (Fin.cases z (Fin.cases (value a) Fin.elim0))

def under (t z a : Term n) : Fin 3 → Term n := triple (raised 1 t) (raised 1 z) a

def afterRecord (t a : Term n) := values (fun d => raised d t) a

def eraseOne (hz : Proof Δ (expression w z)) (a : Term n) :
    Proof Δ (.eq (Action.term (.inst a) .zero (raised 1 z)) z) :=
  (ClaimCode.Path.Fusion.cancel a (withinSelf .zero) hz).eqTrans (raisedZero z)

def afterFrame (ht : Proof Δ (expression w t)) (z a : Term n) (j : Fin 3) :
    Proof Δ (.eq (Action.term (.inst z) .one (afterRecord t a 0 j)) (under t z a j)) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) j
  · exact ClaimCode.Path.Fusion.cancel z (withinSelf .one) ht
  · exact substVar 1 1 z
  · exact fixedSource _ _ _

def afterTuple (ht : Proof Δ (expression w t)) (hz : Proof Δ (expression w z))
    (y a : Term n) (j : Fin 3) :
    Proof Δ (.eq (Action.term (.inst y) .zero (under t z a j)) (triple t z a j)) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) j
  · exact eraseOne ht y
  · exact eraseOne hz y
  · exact fixedSource _ _ _

def atomAt (ht : Proof Δ (expression w t)) (hz : Proof Δ (expression w z))
    (y a : Term n) (u v : Term 3) :
    Proof Δ (.eq (bothAt z y (Pattern.form (afterRecord t a) (.eq u v)))
      (Pattern.form (direct (triple t z a)) (.eq u v))) := by
  have h := (Action.atom (Δ := Δ) (.inst z) .one _ _).eqTrans
    (pairMove 1 (copyExpr _ _ _ _ (afterFrame ht z a) u)
      (copyExpr _ _ _ _ (afterFrame ht z a) v))
  have e := (Action.atom (Δ := Δ) (.inst y) .zero _ _).eqTrans
    (pairMove 1 (copyExpr _ _ _ _ (afterTuple ht hz y a) u)
      (copyExpr _ _ _ _ (afterTuple ht hz y a) v))
  exact (mapTwo Substitution.instantiate h (.refl y)).eqTrans
    ((Action.instanceEq _ _).eqTrans e)

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
