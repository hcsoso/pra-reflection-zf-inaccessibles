import TimeTravelZF.CertificateSessionMinimumSeedDenotationClose
import TimeTravelZF.CertificateNumeralOrderCorrect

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


namespace NumeralSum
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open AllowanceRead (target)
open Translation (bin)
def goal (i t : Term n) :=
  equals (bin (program .add) (target t) (target i)) (target (.binary .add t i))

def start (ctx : Proof Δ (envOk w g)) (t : Term n) : Row Δ w g (goal .zero t) := by
  let σ : Fin 1 → Term n := Fin.cases (target t) Fin.elim0
  have ok : ∀ j, Proof Δ (expression w (σ j)) :=
    fun j => Fin.cases (numeralOk w t) (fun k => Fin.elim0 k) j
  let r := Template.Standard.applyFixed (directValid ok) (fromEnv ctx)
    (show Proof (n := 1) [] (.eq (.binary .add (.var 0) .zero) (.var 0)) from addZero _)
  have e : Proof Δ (.eq (target .zero) (.numeral Base.Equations.literal)) := iterBase _ _
  have e' := e.eqTrans (AnswerCode.exprEq (Term.zero (n := 0)))
  have l : Proof Δ (.eq (bin (program .add) (target t) (appCode .zero (.numeral (program (.zero 0))) .zero))
      (bin (program .add) (target t) (target .zero))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e'.symmEq (.refl _)))))
  exact r.cast (pairMove 1 l (mapOne Target.numerals (addZero t).symmEq))

def stepLaw : Proof (n := 3) [] (.imp (.eq (.binary .add (.var 0) (.var 1)) (.var 2))
    (.eq (.binary .add (.var 0) (.unary .succ (.var 1))) (.unary .succ (.var 2)))) :=
  .impIntro ((addSucc _ _).eqTrans (mapOne .succ (.logical (.premise .zero))))

def advance (ctx : Proof Δ (envOk w g)) (r : Row Δ w g (goal i t)) :
    Row Δ w g (goal (.unary .succ i) t) := by
  let u := Term.binary .add t i
  let σ := headArgs (target t) (target i) (target u)
  have ok : ∀ j, Proof Δ (expression w (σ j)) :=
    fun j => Fin.cases (numeralOk w t) (Fin.cases (numeralOk w i)
      (Fin.cases (numeralOk w u) (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid ok) (fromEnv ctx) stepLaw
  have out := equalsOk (appTwo .add (numeralOk (Δ := Δ) w t) (appOne .succ (numeralOk w i)))
    (appOne .succ (numeralOk w u))
  have e := (mapOne Target.numerals (addSucc (Δ := Δ) t i)).eqTrans (numeralStep u)
  have h := (numeralStep (Δ := Δ) i).symmEq
  exact Row.cast ⟨_,applyRow ctx out l.check r.check⟩ (pairMove 1
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (.refl _)))))) e.symmEq)

def ready (w g t : Term n) := Formula.conj (envOk w g) (expression w (target t))
def stepInput (i p w g t : Term n) :=
  Formula.conj (ready w g t) (Assembly.checked p w g (goal i t))

def baseTemplate :
    Row [ready (.var 0) (.var 1) (.var (n := 3) 2)] (.var 0) (.var 1) (goal .zero (.var 2)) := by
  let A := ready (.var 0) (.var 1) (.var (n := 3) 2)
  have h : Proof [A] A := .logical (.premise .zero)
  exact start h.conjLeft _

def stepTemplate :
    Row [stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)]
      (.var 2) (.var 3) (goal (.unary .succ (.var 0)) (.var 4)) := by
  let A := stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)
  have h : Proof [A] A := .logical (.premise .zero)
  exact advance h.conjLeft.conjLeft ⟨_,h.conjRight⟩

def machine := Program.recNat baseTemplate.programOf stepTemplate.programOf
def build (i w g t : Term n) := Term.app machine (Fin.cases i (headArgs w g t))
def valid (i w g t : Term n) := Assembly.checked (build i w g t) w g (goal i t)

theorem subGoal {m : Nat} (σ : Fin n → Term m) :
    (goal i t).subst σ = goal (i.subst σ) (t.subst σ) := by
  simp only [goal,Translation.bin,equals,AllowanceRead.target,appCode,cons,numberSubst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one]

theorem subReady {m : Nat} (σ : Fin n → Term m) :
    (ready w g t).subst σ = ready (w.subst σ) (g.subst σ) (t.subst σ) := by
  simp only [ready,envOk,expression,AllowanceRead.target,Term.subst_unary,Formula.subst,Term.subst_binary,Term.subst_one]

theorem subCheck {m : Nat} (σ : Fin n → Term m) :
    (Assembly.checked p w g (goal i t)).subst σ =
      Assembly.checked (p.subst σ) (w.subst σ) (g.subst σ) (goal (i.subst σ) (t.subst σ)) := by
  simp only [Assembly.checked,seq,cons,subGoal,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem subBuild {m : Nat} (σ : Fin n → Term m) :
    (build i w g t).subst σ = build (i.subst σ) (w.subst σ) (g.subst σ) (t.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl
    (fun u => Fin.cases rfl (fun v => Fin.elim0 v) u) l) k) j

theorem subValid {m : Nat} (σ : Fin n → Term m) :
    (valid i w g t).subst σ =
      valid (i.subst σ) (w.subst σ) (g.subst σ) (t.subst σ) := by
  rw [valid,subCheck,subBuild]; rfl

def baseValid (ctx : Proof Δ (ready w g t)) : Proof Δ (valid .zero w g t) := by
  let σ := headArgs w g t
  have e := baseTemplate.runAt σ (Δ := Δ) (by rw [subReady]; exact ctx)
  rw [subGoal,Term.subst_zero] at e
  exact (mapOne (course Base.proofStep) (.equation (.recZero baseTemplate.programOf
    stepTemplate.programOf σ))).eqTrans e

def stepValid (ctx : Proof Δ (ready w g t)) (h : Proof Δ (valid i w g t)) :
    Proof Δ (valid (.unary .succ i) w g t) := by
  let σ := headArgs w g t
  let τ : Fin 5 → Term n := Fin.cases i (Fin.cases (build i w g t) σ)
  have e := stepTemplate.runAt τ (Δ := Δ) (by
    rw [stepInput,Formula.subst,subReady,subCheck]
    exact .conjIntro ctx h)
  rw [subGoal,Term.subst_unary] at e
  exact (mapOne (course Base.proofStep) (.equation (.recSucc baseTemplate.programOf
    stepTemplate.programOf σ i))).eqTrans e

def correctRow (ctx : Proof Δ (envOk w g)) (t : Term n) (i : Term n) :
    Row Δ w g (goal i t) := by
  let B := ready (rise w) (rise g) (rise t)
  let A := Formula.imp B (valid (.var 0) (rise w) (rise g) (rise t))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) ?_ ?_
    · simp only [A,B,Formula.instantiate,Formula.subst,subReady,subValid,
        dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (baseValid (.logical (.premise .zero)))
    · simp only [A,B,atSuccessor,Formula.subst,subReady,subValid,
        stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      have hyp : Proof (B :: A :: Δ.map Formula.weaken) A := .logical (.premise (.succ .zero))
      exact stepValid (.logical (.premise .zero)) (hyp.impElim (.logical (.premise .zero)))
  refine ⟨build i w g t,?_⟩
  have e := Proof.allElim i all
  simp only [A,B,Formula.instantiate,Formula.subst,subReady,subValid,
    dropRise,Term.subst,Fin.cases_zero] at e
  exact e.impElim (.conjIntro ctx (numeralOk w t))


end NumeralSum
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
