import TimeTravelZF.CertificateRouteSigns

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Concrete
open Scan.MP
open Plan
variable {Γ : List (Formula 2)}



def param : Term 2 := cons (.var 0) (.var 1)
def compile (t : Term 2) :=
  (TreeScan.Travel.Inputs.Test.term t).apply₂ (lhs (.proj 0 : Program 1)) (rhs (.proj 0))

def read (t : Term 2) : Proof Γ (.eq (.unary (compile t) param) t) := by
  let σ : Fin 1 → Term 2 := Fin.cases param Fin.elim0
  have r : Proof Γ (.eq (.app (.proj 0) σ) param) := .equation (.proj 0 σ)
  have h := binaryComp (TreeScan.Travel.Inputs.Test.term t) _ _ σ
    ((unaryComp tailP _ σ r).eqTrans (pairFields.tailNode (.var 0) (.var 1)))
    ((unaryComp headP _ σ r).eqTrans (pairFields.headNode (.var 0) (.var 1)))
  have q := TreeScan.Travel.Inputs.Test.termEq (Δ := Γ) (Term.var : Fin 2 → Term 2) t
  rw [Term.subst_var] at q
  have same : slots (.var (n := 2) 0) (.var 1) = Term.var := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => Fin.elim0 k) j
  change Proof Γ (.eq _ (.app _ (slots _ _))) at h
  rw [same] at h
  exact h.eqTrans q

structure Data where
  language : HistoryInduction.Language
  trial : Bool
  base : Term 2
  context : Term 2
  argument : Term 2
  branch : Program 3

namespace Data
variable (D : Data)

def plan : Plan where
  language := D.language
  trial := D.trial
  claim := ClaimCode.generator
  base := compile D.base
  context := compile D.context
  argument := compile D.argument
  branch := D.branch
  start := compile (initialSeed (.var 1))

def w := width D.trial D.base
def rows : Term 2 := catalogue (.var 1)
def accepted := D.plan.signed.accepts rows param

def bound : Proof Γ (.eq (D.plan.W param) D.w) := by
  unfold Plan.W w plan
  dsimp only
  cases D.trial
  · exact read _
  · exact mapOne .succ (read _)

def begins : Proof Γ (D.plan.starts rows (.numeral 10) param) :=
  read (initialSeed (.var 1))

def contextOk (ctx : Proof Γ (envOk D.w D.context)) :
    Proof Γ (envOk (D.plan.W param) (D.plan.G param)) :=
  (mapTwo Context.valid (read D.context) D.bound).eqTrans ctx

def termOk (arg : Proof Γ (expression D.w D.argument)) :
    Proof Γ (expression (D.plan.W param) (D.plan.T param)) :=
  (mapTwo Expression.valid (read D.argument) D.bound).eqTrans arg

def addressEq (a : Term 2) :
    Proof Γ (.eq (atAddress D.trial D.argument a)
      (atAddress D.trial (D.plan.T param) a)) :=
  mapTwo Substitution.instantiate (.refl _) (read D.argument).symmEq

def resultRow {a : Term 2} (h : HistoryRow D.language Γ (D.plan.W param) (D.plan.G param) a) :
    HistoryRow D.language Γ D.w D.context a :=
  ⟨_,h.check.eqTrans (mapTwo .nodeCode D.bound (mapTwo .nodeCode (read _) (.refl _)))⟩

def refute (ctx : Proof Γ (envOk D.w D.context)) (arg : Proof Γ (expression D.w D.argument))
    (ok : Proof Γ D.accepted)
    (answer : HistoryRow D.language Γ D.w D.context
      (atAddress D.trial D.argument (.unary (answers ClaimCode.generator) (.var 1)))) :
    HistoryRow D.language Γ D.w D.context bottom := by
  have h := answer.cast (D.addressEq _)
  exact D.resultRow (D.plan.signed.rejectAnswer ClaimCode.safe (D.contextOk ctx)
    (D.termOk arg) D.begins ok ⟨_,h.check.eqTrans
      (mapTwo .nodeCode D.bound.symmEq (mapTwo .nodeCode (read D.context).symmEq (.refl _)))⟩)

end Data
end Concrete
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode