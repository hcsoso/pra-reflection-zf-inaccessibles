import TimeTravelZF.CertificateMatchingRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan
open Path.ArithmeticRead (directValid)
open Path (fromEnv packed component componentOk)
open AnswerCode.Route.Service (numeralStep)
variable {t z f : Term n}

def ready (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y)) :
    Proof Δ (args w (numbers f) y) :=
  .conjIntro (numbersOk hf) hy

def extended (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (ha : Proof Δ (expression w a)) :
    Proof Δ (args w (numbers (extend f a)) (packed a y)) :=
  ready (extendedOk hf ha) (appTwo .pairCode ha hy)

def head (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (ha : Proof Δ (expression w a)) :
    Row Δ w g (entry .zero (numbers (extend f a)) (packed a y)) := by
  have v : ∀ j, Proof Δ (expression w (slots a y j)) :=
    fun j => Fin.cases ha (Fin.cases hy (fun k => Fin.elim0 k)) j
  exact headRow ctx hf ha (componentOk .zero (appTwo .pairCode ha hy))
    (Path.first (directValid v) (fromEnv ctx))

def tail (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (ha : Proof Δ (expression w a)) (h : Row Δ w g (entry i (numbers f) y)) :
    Row Δ w g (entry (.unary .succ i) (numbers (extend f a)) (packed a y)) := by
  have v : ∀ j, Proof Δ (expression w (slots a y j)) :=
    fun j => Fin.cases ha (Fin.cases hy (fun k => Fin.elim0 k)) j
  exact tailRow ctx hf ha (componentOk i hy)
    (componentOk (.unary .succ i) (appTwo .pairCode ha hy)) h
    (Path.later (directValid v) (fromEnv ctx) i)

def readOld (ctx : Proof Δ (envOk w g))
    (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (ha : Proof Δ (expression w a))
    (h : Row Δ w g (linksAt (numbers f) y k))
    (lt : Proof Δ (lower k (.unary .succ i))) :
    Row Δ w g (entry (.unary .succ i) (numbers (extend f a)) (packed a y)) :=
  tail ctx hf hy ha (select (ready hf hy) ctx h lt)

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode