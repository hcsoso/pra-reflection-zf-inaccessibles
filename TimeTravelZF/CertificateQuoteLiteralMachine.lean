import TimeTravelZF.CertificateQuoteLiteralStep

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


namespace Literal
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open TreeScan.Travel.Inputs (Test.termEq)
def baseCode := TreeScan.Travel.Inputs.Test.term (initial (.var (n := 2) 0) (.var 1))
def stepCode := TreeScan.Travel.Inputs.Test.term (advance (.var (n := 4) 0) (.var 1) (.var 2) (.var 3))
def machine := Program.recNat baseCode stepCode
def build (i w g : Term n) := Term.ternary machine i w g

set_option linter.unusedSimpArgs false in
theorem subInitial {m : Nat} (σ : Fin n → Term m) :
    (initial w g).subst σ = initial (w.subst σ) (g.subst σ) := by
  simp only [initial,row,seq,equals,source,run,appCode,args0,zeroCode,cons,
    numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]

set_option linter.unusedSimpArgs false in
theorem subAdvance {m : Nat} (σ : Fin n → Term m) :
    (advance i p w g).subst σ = advance (i.subst σ) (p.subst σ) (w.subst σ) (g.subst σ) := by
  simp only [advance,replacement,pattern,instanceOf,target,unfolded,successorCode,Walk.var,
    row,seq,equals,source,run,appCode,args0,zeroCode,cons,numberSubst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one]

def baseEq (w g : Term n) : Proof Δ (.eq (build .zero w g) (initial w g)) := by
  have e := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) (slots w g)
    (initial (.var 0) (.var 1))
  rw [subInitial] at e
  exact (Proof.equation (.recZero baseCode stepCode (slots w g))).eqTrans e

def stepEq (i w g : Term n) :
    Proof Δ (.eq (build (.unary .succ i) w g) (advance i (build i w g) w g)) := by
  let σ : Fin 4 → Term n := Fin.cases i (Fin.cases (build i w g) (slots w g))
  have e := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) σ (advance (.var 0) (.var 1) (.var 2) (.var 3))
  rw [subAdvance] at e
  exact (Proof.equation (.recSucc baseCode stepCode (slots w g) i)).eqTrans e

end Literal

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked