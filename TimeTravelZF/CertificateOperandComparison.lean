import TimeTravelZF.CertificateOperandVerified

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

namespace Compute
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Path.ArithmeticRead.Traverse (call callEq five firstArg lastArg)
open Translation (fromTail fromLeft fromRight leftAt rightAt)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
variable {e s q : Term n}

def pack (w g i p f y : Term n) := pair (pair w g) (pair (pair i p) (pair f y))

def emitBoth (w g i p f y a : Term n) := run a (pack w g i p f y)

def extract (a s : Term n) :=
  inputs (Path.ArithmeticRead.Traverse.base s) (Path.ArithmeticRead.Traverse.context s)
    (index s) (ticket s) (firstArg s) (lastArg s) a (run a s)

def readPack (w g i p f y a : Term n) (j : Fin 8) :
    Proof Δ (.eq (extract a (pack w g i p f y) j) (inputs w g i p f y a (emitBoth w g i p f y a) j)) := by
  have l := pairFields.left (Γ := Δ) (pair w g) (pair (pair i p) (pair f y))
  have r := pairFields.right (Γ := Δ) (pair w g) (pair (pair i p) (pair f y))
  have k := (mapOne .leftCode r).eqTrans (pairFields.left (pair i p) (pair f y))
  have t := (mapOne .rightCode r).eqTrans (pairFields.right (pair i p) (pair f y))
  refine Fin.cases ((mapOne .leftCode l).eqTrans (pairFields.left _ _)) (fun j => ?_) j
  refine Fin.cases ((mapOne .rightCode l).eqTrans (pairFields.right _ _)) (fun j => ?_) j
  refine Fin.cases ((mapOne .leftCode k).eqTrans (pairFields.left _ _)) (fun j => ?_) j
  refine Fin.cases ((mapOne .rightCode k).eqTrans (pairFields.right _ _)) (fun j => ?_) j
  refine Fin.cases ((mapOne .leftCode t).eqTrans (pairFields.left _ _)) (fun j => ?_) j
  refine Fin.cases ((mapOne .rightCode t).eqTrans (pairFields.right _ _)) (fun j => ?_) j
  refine Fin.cases (.refl a) (fun j => ?_) j
  exact Fin.cases (.refl _) (fun k => Fin.elim0 k) j

def completeBoth (w g i p f y a : Term n) :
    Proof Δ (request w g i p f y a (emitBoth w g i p f y a)) := by
  let s := pack w g i p f y
  have h : Proof Δ (full.subst (extract a s)) := by
    unfold extract
    rw [subFull]
    exact verified a s
  rw [← subFull]
  exact AnswerCode.Route.Compiler.transport free (readPack w g i p f y a) h

/-- From a certificate matching the numerical frame to the tuple, compute
certificates for the two readings and for the corresponding closure. -/
def certifyBoth (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i a))
    (links : Proof Δ (checked p w g (Matching.linksAt f y i))) :
    Proof Δ (checked (emitBoth w g i p f y a) w g (joint a f y)) :=
  (completeBoth _ _ _ _ _ _ _).impElim
    (.conjIntro (.conjIntro ctx (.conjIntro hf (.conjIntro hy links))) ok)

def emit (w g i p f y a : Term n) := row w g (goal a f y) 3 (emitBoth w g i p f y a)

def certify (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i a))
    (links : Proof Δ (checked p w g (Matching.linksAt f y i))) :
    Proof Δ (checked (emit w g i p f y a) w g (goal a f y)) :=
  leftRow ctx (goalOk hf hy ok) (certifyBoth ctx hf hy ok links)

def closure (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i a))
    (links : Row Δ w g (Matching.linksAt f y i)) :
    Row Δ w g (Closure.conclusion a f) :=
  ⟨_,rightRow ctx (Closure.conclusionOk hf ok) (certifyBoth ctx hf hy ok links.check)⟩

def comparison (ctx : Proof Δ (envOk w g)) (hf : Proof Δ (expression w f))
    (hy : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i a))
    (links : Row Δ w g (Matching.linksAt f y i)) : Row Δ w g (goal a f y) :=
  ⟨_,certify ctx hf hy ok links.check⟩

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode