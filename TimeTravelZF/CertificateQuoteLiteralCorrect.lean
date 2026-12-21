import TimeTravelZF.CertificateQuoteLiteralMachine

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

def valid (i w g : Term n) := Assembly.checked (build i w g) w g (goal i)

def baseValid (ctx : Proof Δ (envOk w g)) : Proof Δ (valid .zero w g) :=
  (mapOne (course Base.proofStep) (baseEq w g)).eqTrans (initialOk ctx)

def stepValid (ctx : Proof Δ (envOk w g)) (h : Proof Δ (valid i w g)) :
    Proof Δ (valid (.unary .succ i) w g) :=
  (mapOne (course Base.proofStep) (stepEq i w g)).eqTrans (advanceOk ctx h)

set_option linter.unusedSimpArgs false in
theorem subValid {m : Nat} (σ : Fin n → Term m) :
    (valid i w g).subst σ = valid (i.subst σ) (w.subst σ) (g.subst σ) := by
  simp only [valid,Assembly.checked,build,goal,seq,equals,target,source,run,appCode,args0,
    zeroCode,cons,numberSubst,Formula.subst,Term.subst_binary,Term.subst_ternary,
    Term.subst_unary,Term.subst_zero,Term.subst_one]

def correctRow (ctx : Proof Δ (envOk w g)) (i : Term n) : Row Δ w g (goal i) := by
  let A := Formula.imp (envOk (rise w) (rise g)) (valid (.var 0) (rise w) (rise g))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,envOk,Term.subst_binary,Term.subst_one,subValid,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (baseValid (.logical (.premise .zero)))
    · simp only [A,atSuccessor,Formula.subst,envOk,Term.subst_binary,Term.subst_one,subValid,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      have hyp : Proof (envOk (rise w) (rise g) :: A :: Δ.map Formula.weaken) A :=
        .logical (.premise (.succ .zero))
      exact stepValid (.logical (.premise .zero)) (hyp.impElim (.logical (.premise .zero)))
  refine ⟨build i w g,?_⟩
  have e := Proof.allElim i all
  simp only [A,Formula.instantiate,Formula.subst,envOk,Term.subst_binary,Term.subst_one,
    subValid,dropRise,Term.subst,Fin.cases_zero] at e
  exact e.impElim ctx

def variableRow (G : Ambient Δ w) (x : Term n) :
    Row Δ w (G.tail 0) (normalized 0 (quotedTerm (cons .zero x)) (target x)) := by
  have lit := Checked.literalOk (Δ := Δ) x
  have e := varEq (Δ := Δ) x .zero
  have ok := (mapTwo Symbol.valid e (.refl _)).eqTrans (tagOk 0 lit)
  have tag := (tagRow (G.valid 0) 0 lit).cast (pairMove 1 (runMove e) (.refl _)).symmEq
  have num : Ground Δ (target x) := ⟨fun v => numeralOk v x,
    fun r d => AnswerCode.Route.Service.fixedNumeral r d x⟩
  exact normalize G 0 (runGround ok) (runGround lit) num tag (correctRow (G.valid 0) x)

end Literal

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked