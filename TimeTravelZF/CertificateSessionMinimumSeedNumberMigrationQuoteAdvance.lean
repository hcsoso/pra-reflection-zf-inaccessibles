import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteTuple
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
def advance (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (le : Proof Δ (lower w (.unary .succ (.unary .succ i)))) (h : Row Δ w g (goal i a)) :
    Row Δ w g (goal (.unary .succ i) a) := by
  let j := cons .zero (.unary .succ i)
  let σ := Shape.vec5 (bag i) a (target i) (run i a) j
  have hv := withinPrev le
  have hl := (packedAt (program .nodeCode) (fun {_ _} => fixedSymbol .nodeCode) w i).impElim hv
  have hr := ((Matrix.prove w i a).impElim ha).impElim hv
  have v : ∀ k, Proof Δ (expression w (σ k)) :=
    Fin.cases hl (Fin.cases ha (Fin.cases (numeralOk _ _)
      (Fin.cases hr (Fin.cases (variableOk le) (fun k => Fin.elim0 k)))))
  let p := law (cons (.var (n := 5) 4) (.var 0)) (.var 1) (.unary .succ (.var 2))
    (TupleCode.frame (.var 4) (.var 3))
  let u := directValid v
  have t := Template.Standard.applyFixed u (ClaimCode.Path.fromEnv ctx)
    (growLaw (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
  have o := Pattern.formProof u.valid p
  let r : Row Δ w g (Pattern.form (direct σ) p) := ⟨_, applyRow ctx o t.check h.check⟩
  have eq := (Matrix.stepEq (Δ := Δ) i a).eqTrans (Matrix.layerEq _ _)
  exact r.cast (move (a := a) (bagEq i).symmEq (.refl _) (numeralStep i).symmEq eq.symmEq)

def ready (w g a i : Term n) :=
  Formula.conj (envOk w g) (.conj (expression w a) (lower w (.unary .succ i)))
def stepInput (i p w g a : Term n) :=
  Formula.conj (ready w g a (.unary .succ i)) (Assembly.checked p w g (goal i a))
open ClaimCode.Matching (headArgs)
def baseTemplate : Row [ready (.var 0) (.var 1) (.var (n := 3) 2) .zero]
    (.var 0) (.var 1) (goal .zero (.var 2)) := by
  have h : Proof [ready (.var 0) (.var 1) (.var (n := 3) 2) .zero] (ready (.var 0) (.var 1) (.var 2) .zero) :=
    .logical (.premise .zero)
  exact start h.conjLeft h.conjRight.conjLeft

def stepTemplate :
    Row [stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)]
      (.var 2) (.var 3) (goal (.unary .succ (.var 0)) (.var 4)) := by
  let t := stepInput (.var 0) (.var 1) (.var 2) (.var 3) (.var (n := 5) 4)
  have h : Proof [t] t := .logical (.premise .zero)
  exact advance h.conjLeft.conjLeft h.conjLeft.conjRight.conjLeft h.conjLeft.conjRight.conjRight
    ⟨_,h.conjRight⟩

def machine := Program.recNat baseTemplate.programOf stepTemplate.programOf
def build (i w g a : Term n) := Term.app machine (Fin.cases i (headArgs w g a))
def valid (i w g a : Term n) := Assembly.checked (build i w g a) w g (goal i a)

theorem subGoal (σ : Fin n → Term m) :
    (goal i a).subst σ = goal (i.subst σ) (a.subst σ) := by
  simp only [goal,proofAt,law,Pattern.form,Assembly.conj,equals,cons,Term.subst_binary,Pattern.substNum,
    Term.subst_one,Pattern.substExpr]
  have h : (fun j => (direct (four (bag i) a (target i) (run i a)) 0 j).subst σ) =
      direct (four (bag (i.subst σ)) (a.subst σ) (target (i.subst σ))
        (run (i.subst σ) (a.subst σ))) 0 := by
    funext j
    change (four (bag i) a (target i) (run i a) j).subst σ = four _ _ _ _ j
    refine Fin.cases ?_ (Fin.cases rfl (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)))) j <;>
      simp only [bag,run,SourceProgram.Checked.AllowanceRead.target,four,Fin.cases_zero,Fin.cases_succ,
        Term.subst_binary,Term.subst_unary]
  rw [h]

end Fold
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote