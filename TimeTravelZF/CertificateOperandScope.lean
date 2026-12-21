import TimeTravelZF.CertificateOperandLaws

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

def projectOk (hy : Proof Δ (expression w y)) (h : Proof Δ (inTerm i a)) :
    Proof Δ (expression w (projected a y)) := by
  let env := TreeScan.Travel.pair w y
  have l := pairFields.left (Γ := Δ) w y
  have r := pairFields.right (Γ := Δ) w y
  have ok : Proof Δ (Instancing.usable env) := (mapTwo Expression.valid r l).eqTrans hy
  have e := mapTwo .add l (.refl .zero)
  have z := TupleSyntax.termProof w .zero (TupleSyntax.mask _ (needLive h))
  have p := (Instancing.run Instancing.localStep env .zero (TupleSyntax.arithmetic a .zero) ok).conjLeft.impElim
    ((mapTwo Expression.valid (.refl _) (mapOne .succ e)).eqTrans z)
  have t := mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step)
    (.refl (TupleSyntax.arithmetic a .zero)) (.refl .zero) r.symmEq)
  exact (mapTwo Expression.valid t (e.eqTrans (addZero w)).symmEq).eqTrans p

def goalOk (hf : Proof Δ (expression w f)) (hy : Proof Δ (expression w y))
    (h : Proof Δ (inTerm i a)) : Proof Δ (well w (goal a f y)) :=
  equalsOk (evaluatedOk hf h) (projectOk hy h)

def four (z x f t : Term n) : Fin 4 → Term n := Fin.cases z (Fin.cases x (slots f t))
def six (z x b f t u : Term n) : Fin 6 → Term n := Fin.cases z (Fin.cases x (four b f t u))

def fourOk (hz : Proof Δ (expression w z)) (hx : Proof Δ (expression w x))
    (hf : Proof Δ (expression w f)) (ht : Proof Δ (expression w t)) :
    ∀ j, Proof Δ (expression w (four z x f t j)) :=
  fun j => Fin.cases hz (Fin.cases hx (Fin.cases hf (Fin.cases ht (fun k => Fin.elim0 k)))) j

def sixOk (hz : Proof Δ (expression w z)) (hx : Proof Δ (expression w x))
    (hb : Proof Δ (expression w b)) (hf : Proof Δ (expression w f))
    (ht : Proof Δ (expression w t)) (hu : Proof Δ (expression w u)) :
    ∀ j, Proof Δ (expression w (six z x b f t u j)) :=
  fun j => Fin.cases hz (Fin.cases hx (fourOk hb hf ht hu)) j

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode