import TimeTravelZF.CertificateRouteBinders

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
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}


open Compiler (permitted)
open Compiler.Layout (localInputs)
open Uniform (hypotheses)
open PRA.Specialize (closed)

def rootWidth : Term 2 := head (.var 0)
def source : Term 2 := rest (.var 0)
def body : Term 2 := head (.var 1)
def key : Term 2 := rest (.var 1)
def ρ := slots rootWidth source

def localData : Proof localInputs (permitted rootWidth source body key) :=
  .logical (.premise .zero)

def localKey : Proof localInputs (.eq key (.binary .add (.numeral 10) (.unary .succ (Compiler.origin key)))) :=
  localData.conjRight.conjRight.conjRight

def liftProof {A : Formula 2} (h : Proof hypotheses A) : Proof localInputs (A.subst ρ) :=
  (closed ρ (show Proof [] (.imp (Uniform.admissible (.var 0) (.var 1)) A)
    from .impIntro h)).impElim (by
      simp only [Uniform.admissible,Formula.subst,Term.subst_binary,Term.subst_one]
      exact localData.conjLeft)

theorem substWidth (v : Term 2) (j : Nat) :
    (Pattern.width v j).subst ρ = Pattern.width (v.subst ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (Term.unary .succ (Pattern.width v j)).subst ρ =
      Term.unary .succ (Pattern.width (v.subst ρ) j)
    rw [Term.subst_unary,ih]

def localAmbient {v : Term 2} (G : Ambient hypotheses v) :
    Ambient localInputs (v.subst ρ) where
  tail j := (G.tail j).subst ρ
  valid j := by
    have h := liftProof (G.valid j)
    simpa only [envOk,Formula.subst,Term.subst_binary,Term.subst_one,substWidth] using h
  shift j := by
    have h := liftProof (G.shift j)
    simpa only [outerCtx,Formula.subst,Term.subst_unary] using h

def liftHistory {v q c : Term 2} (h : HistoryRow L hypotheses v q c) :
    HistoryRow L localInputs (v.subst ρ) (q.subst ρ) (c.subst ρ) := by
  refine ⟨h.code.subst ρ,?_⟩
  have p := liftProof h.check
  simpa only [Rules.ok,Scan.read,seq,cons,Formula.subst,Term.subst_binary,Term.subst_unary] using p

structure Site (B : Compiler.Layout) where
  ambient : Ambient hypotheses (width B.trial B.base)
  context : ambient.tail 0 = B.context
  arg : Proof hypotheses (expression (width B.trial B.base) B.argument)

namespace Site
variable {B : Compiler.Layout} (S : Site B)

def W (B : Compiler.Layout) := B.widthAt rootWidth source
def T (B : Compiler.Layout) := B.address rootWidth source
def selector (B : Compiler.Layout) := atAddress B.trial (T B)
  (equals (.numeral keyCode) (.unary Target.numerals key))

def space : Ambient localInputs (W B) where
  tail j := (S.ambient.tail j).subst ρ
  valid j := by
    have h := (localAmbient S.ambient).valid j
    change Proof localInputs (envOk (Pattern.width ((width B.trial B.base).subst ρ) j)
      ((S.ambient.tail j).subst ρ)) at h
    rw [Plan.subWidth] at h
    exact h
  shift j := (localAmbient S.ambient).shift j

def argument : Proof localInputs (expression (W B) (T B)) := by
  have h := liftProof S.arg
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one,Plan.subWidth] at h
  exact h

def keyOk : Proof localInputs (well (W B) (selector B)) :=
  atAddressOk B.trial S.argument (equalsOk (AnswerCode.keyOk _) (numeralOk _ _))

def inside := openClaim S.space S.keyOk S.argument body
def result := HistoryRow B.language localInputs (.unary .succ (.unary .succ (W B)))
  (S.inside.tail 0) bottom

def discharge (r : S.result) : B.localRow := by
  have h := closeClaim S.space S.keyOk S.argument r
  have e : S.space.tail 0 = B.contextAt rootWidth source := congrArg (Term.subst ρ) S.context
  rw [e] at h
  exact h

def finish (r : S.result)
    (answer : HistoryRow B.language hypotheses (width B.trial B.base) B.context
      (atAddress B.trial B.argument (.unary (answers ClaimCode.generator) (.var 1)))) :
    HistoryRow B.language hypotheses (width B.trial B.base) B.context bottom := by
  have h := S.ambient.valid 0
  rw [S.context] at h
  exact B.finish (S.discharge r) h S.arg (.logical (.premise .zero)) answer

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode