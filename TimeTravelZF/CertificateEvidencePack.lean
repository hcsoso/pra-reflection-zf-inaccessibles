import TimeTravelZF.CertificateJournalAnswer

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

def bothAt (z y a : Term n) :=
  instanceOf (Action.form (.inst z) .one a) y

def atField (t z y a : Term n) := bothAt z y (opened false t (.numeral 2) a)

def moveBoth (z y : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (bothAt z y a) (bothAt z y b)) :=
  mapTwo Substitution.instantiate (openMove z .one h) (.refl _)

def pairAtBoth (z y a b : Term n) :
    Proof Δ (.eq (bothAt z y (Assembly.conj a b))
      (Assembly.conj (bothAt z y a) (bothAt z y b))) :=
  (mapTwo Substitution.instantiate (openPair false z .one a b) (.refl y)).eqTrans
    (Plan.pairEq false y _ _)

def takeBoth (z a : Term n) :
    Proof Δ (.eq (instanceOf (existsCode a) z)
      (existsCode (Action.form (.inst z) .one a))) :=
  (Action.instanceEq _ _).eqTrans (openExists false z .zero a)

def pack (ctx : Proof Δ (envOk w g)) (hz : Proof Δ (expression w z))
    (hy : Proof Δ (expression w y))
    (ok : Proof Δ (well (.unary .succ (.unary .succ w)) a))
    (data : Row Δ w g (bothAt z y a)) : Row Δ w g (envelope a) := by
  have valid := Instancing.preserves (exOk ok) hz
  have inner := insideExists (Translation.moveWell (takeBoth z a).symmEq valid)
  have packed := Row.cast ⟨_,packRow ctx inner hy data.check⟩ (takeBoth z a).symmEq
  exact ⟨_,packRow ctx (exOk ok) hz packed.check⟩

def denialEq (t z y a : Term n) :
    Proof Δ (.eq (atField t z y (denial a)) (Assembly.neg (truth a y))) := by
  have fixed := untouched (Δ := Δ) false t (negOk (ClaimCode.truthOk .one a))
    (negOk (ClaimCode.truthOk (.numeral 2) a))
  have one := Inert.fixedForm (Δ := Δ) (.inst z) (negOk (ClaimCode.truthOk .zero a))
  exact (moveBoth z y fixed).eqTrans
    ((mapTwo Substitution.instantiate one (.refl y)).eqTrans
      ((Route.arrowEq false y _ _).eqTrans (pairMove 3 (.refl _) (bottomEq false y))))

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Service.Packing
