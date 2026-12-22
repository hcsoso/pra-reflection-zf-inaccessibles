import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteAdvance
import TimeTravelZF.CertificateSessionMinimumBodyClosed
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open SeedDenotation (tagEq pairEq)
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open Matrix (shape)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)
open Script.Counter (specializeAt countNil countNode nilTuple snocTuple block)
open RootCut (four)
open TupleCode (blocks layer)
open SeedInput
variable {i : Term n}

namespace Fold
open ClaimCode.Matching (headArgs)
theorem subReady (σ : Fin n → Term m) :
    (ready w g a i).subst σ = ready (w.subst σ) (g.subst σ) (a.subst σ) (i.subst σ) := by
  simp only [ready,envOk,expression,lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]

theorem subCheck (σ : Fin n → Term m) :
    (Assembly.checked p w g (goal i a)).subst σ =
      Assembly.checked (p.subst σ) (w.subst σ) (g.subst σ) (goal (i.subst σ) (a.subst σ)) := by
  simp only [Assembly.checked,seq,cons,subGoal,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem subBuild (σ : Fin n → Term m) :
    (build i w g a).subst σ = build (i.subst σ) (w.subst σ) (g.subst σ) (a.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl
    (fun u => Fin.cases rfl (fun v => Fin.elim0 v) u) l) k) j

theorem subValid (σ : Fin n → Term m) :
    (valid i w g a).subst σ =
      valid (i.subst σ) (w.subst σ) (g.subst σ) (a.subst σ) := by
  rw [valid,subCheck,subBuild]; rfl

def baseValid (ctx : Proof Δ (ready w g a .zero)) : Proof Δ (valid .zero w g a) := by
  let σ := headArgs w g a
  have e := baseTemplate.runAt σ (Δ := Δ) (by rw [subReady,Term.subst_zero]; exact ctx)
  rw [subGoal,Term.subst_zero] at e
  exact (mapOne (course Base.proofStep) (.equation (.recZero baseTemplate.programOf
    stepTemplate.programOf σ))).eqTrans e

def stepValid (ctx : Proof Δ (ready w g a (.unary .succ i))) (h : Proof Δ (valid i w g a)) :
    Proof Δ (valid (.unary .succ i) w g a) := by
  let σ := headArgs w g a
  let τ : Fin 5 → Term n := Fin.cases i (Fin.cases (build i w g a) σ)
  have e := stepTemplate.runAt τ (Δ := Δ) (by
    rw [stepInput,Formula.subst,subReady,Term.subst_unary,subCheck]
    exact .conjIntro ctx h)
  rw [subGoal,Term.subst_unary] at e
  exact (mapOne (course Base.proofStep) (.equation (.recSucc baseTemplate.programOf
    stepTemplate.programOf σ i))).eqTrans e

def previous (ctx : Proof Δ (ready w g a (.unary .succ i))) : Proof Δ (ready w g a i) :=
  .conjIntro ctx.conjLeft (.conjIntro ctx.conjRight.conjLeft (withinPrev ctx.conjRight.conjRight))

def row (ctx : Proof Δ (ready w g a i)) : Row Δ w g (goal i a) := by
  let A := Formula.imp (ready (rise w) (rise g) (rise a) (.var 0))
    (valid (.var 0) (rise w) (rise g) (rise a))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,subReady,subValid,
        dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (baseValid (.logical (.premise .zero)))
    · simp only [A,atSuccessor,Formula.subst,subReady,subValid,
        stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      let B := ready (rise w) (rise g) (rise a) (.unary .succ (.var 0))
      have hyp : Proof (B :: A :: Δ.map Formula.weaken) A := .logical (.premise (.succ .zero))
      exact stepValid (.logical (.premise .zero)) (hyp.impElim (previous (.logical (.premise .zero))))
  have e := Proof.allElim i all
  simp only [A,Formula.instantiate,Formula.subst,subReady,subValid,
    dropRise,Term.subst,Fin.cases_zero] at e
  exact ⟨_,e.impElim ctx⟩

end Fold
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote