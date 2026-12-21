import TimeTravelZF.CertificateRouteOpen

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

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}


def compat (x : Term n) := Pattern.form (ClaimCode.bindings x) ClaimCode.shape
def agrees (x : Term n) := Pattern.form (ClaimCode.bindings x) ClaimCode.agrees
def tests (x : Term n) := Term.unary ClaimCode.checks x
def denial (x : Term n) := Assembly.neg (.unary ClaimCode.truthP x)

def evidence (trial : Bool) (t x : Term n) :=
  let F := opened trial t (.numeral 2)
  Assembly.conj (F (compat x))
    (Assembly.conj (F (agrees x)) (Assembly.conj (F (tests x)) (F (denial x))))

def envelope (a : Term n) := existsCode (existsCode a)
def claim (trial : Bool) (t x : Term n) := atAddress trial t (.unary ClaimCode.generator x)

def peel (trial : Bool) (t x : Term n) :
    Proof Δ (.eq (claim trial t x) (envelope (evidence trial t x))) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ ClaimCode.template
  rw [ClaimCode.substTemplate] at h
  have e := (Plan.addressMove trial t h).eqTrans (openAddress trial t _)
  let d := Term.numeral (n := n) 2
  let m := Assembly.conj (tests x) (denial x)
  let r := Assembly.conj (agrees x) m
  have tail := (openPair (Δ := Δ) trial t d (agrees x) m).eqTrans
    (pairMove 2 (.refl _) (openPair trial t d (tests x) (denial x)))
  have body := (openPair trial t d (compat x) r).eqTrans (pairMove 2 (.refl _) tail)
  have one := (openExists trial t .one (Assembly.conj (compat x) r)).eqTrans
    (mapTwo .nodeCode (.refl _) body)
  exact e.eqTrans ((openExists trial t .zero _).eqTrans (mapTwo .nodeCode (.refl _) one))

def evidenceOk (trial : Bool) (arg : Proof Δ (expression (width trial w) t)) (x : Term n) :
    Proof Δ (well (.unary .succ (.unary .succ (width trial w))) (evidence trial t x)) :=
  insideExists (insideExists (Translation.moveWell (peel trial t x).symmEq
    (atAddressOk trial arg (ClaimCode.safe w x))))

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode