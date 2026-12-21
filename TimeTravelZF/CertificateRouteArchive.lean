import TimeTravelZF.CertificateRoutePosition

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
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



def catalogue (a : Term n) := Term.unary entries a
def initialSeed (a : Term n) := Term.binary .add (.numeral 10) (.unary Lists.size (catalogue a))

def unfoldAnswers (f : Program 1) (a : Term n) :
    Proof Δ (.eq (.unary (answers f) a) (result f (catalogue a) (initialSeed a))) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  have es : Proof Δ (.eq (.app entries xs) (catalogue a)) := .refl _
  have p := binaryComp .add _ _ xs (constantAt 10 xs) (unaryComp Lists.size _ xs es)
  exact unaryComp headP _ xs (binaryComp (fold keyCode f) _ _ xs es p)

def expose (start : Proof Δ (P.starts (catalogue a) (.numeral 10) e)) :
    Proof Δ (.eq (atAddress P.trial (P.T e) (.unary (answers P.claim) a))
      (P.goal (catalogue a) e)) :=
  addressMove _ _ ((unfoldAnswers _ _).eqTrans
    (mapOne headP (mapTwo (fold keyCode P.claim) (.refl _) start.symmEq)))

/-- The history proof returned by the archive and the proof built by the
list machine share the same context, including any open trial binder. -/
def rejectAnswer (safe : Safe P.claim)
    (ctx : Proof Δ (envOk (P.W e) (P.G e))) (arg : Proof Δ (expression (P.W e) (P.T e)))
    (start : Proof Δ (P.starts (catalogue a) (.numeral 10) e))
    (ok : Proof Δ (P.accepts (catalogue a) e))
    (answer : HistoryRow P.language Δ (P.W e) (P.G e)
      (atAddress P.trial (P.T e) (.unary (answers P.claim) a))) :
    HistoryRow P.language Δ (P.W e) (P.G e) bottom :=
  HistoryRow.apply ⟨_,P.certify safe ctx arg ok⟩ (answer.cast (P.expose start))

end Plan

end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode