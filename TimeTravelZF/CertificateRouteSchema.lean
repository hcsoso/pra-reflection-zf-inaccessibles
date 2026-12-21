import TimeTravelZF.CertificateRouteCompile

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

namespace Compiler
open Concrete Enumeration
open Script.Scan (scopeValue nonzeroTerm)
open Bounds (inForm)
open PRA.Specialize (termComp formulaComp closed)
variable {m : Nat} {Γ : List (Formula 2)}


/-- The three templates are independent of the code being generated. -/
structure Layout where
  language : HistoryInduction.Language
  trial : Bool
  base : Term 2
  context : Term 2
  argument : Term 2

def relative (i : Term n) := diff i (.numeral 10)
def origin (i : Term n) := Term.unary .pred (relative i)
def limit (w x i : Term n) := Plan.flagAt (endState x w (relative i))
def permitted (w x a i : Term n) :=
  Formula.conj (Uniform.admissible w x)
    (.conj (Enumeration.position (Plan.catalogue x) (origin i) a)
      (.conj (inForm (limit w x i) a) (.eq i (plus (.numeral 10) (.unary .succ (origin i))))))

namespace Layout
variable (B : Layout)

def instantiate (c : Term 2) : Concrete.Data :=
  ⟨B.language,B.trial,B.base,B.context,B.argument,programFor c⟩

def widthAt (w x : Term n) := width B.trial (B.base.subst (slots w x))
def contextAt (w x : Term n) := B.context.subst (slots w x)
def address (w x : Term n) := B.argument.subst (slots w x)
def clauseAt (w x a i : Term n) :=
  let t := B.address w x
  Assembly.conj (atAddress B.trial t (equals (.numeral keyCode) (.unary Target.numerals i)))
    (atAddress B.trial t (.unary ClaimCode.generator a))

def valid (w x a i c : Term n) :=
  (rules B.language).ok c (B.widthAt w x) (B.contextAt w x) (Assembly.neg (B.clauseAt w x a i))
def law (w x a i c : Term n) := Formula.imp (permitted w x a i) (B.valid w x a i c)
def schema := B.law (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4)

theorem free : QuantifierFree B.schema :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))) (.eq _ _)

theorem templateSub (σ : Fin n → Term m) (t : Term 2) (w x : Term n) :
    (t.subst (slots w x)).subst σ = t.subst (slots (w.subst σ) (x.subst σ)) := by
  rw [termComp]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem subLaw (σ : Fin n → Term m) (w x a i c : Term n) :
    (B.law w x a i c).subst σ =
      B.law (w.subst σ) (x.subst σ) (a.subst σ) (i.subst σ) (c.subst σ) := by
  simp only [law,permitted,Uniform.admissible,Enumeration.position,Enumeration.after,
    TreeScan.Travel.drop,TreeScan.Travel.cat,origin,relative,diff,plus,extent,Plan.sizeOfList,
    Plan.catalogue,inForm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,scopeValue,limit,endState,
    travel,frame,Plan.pack,Plan.flagAt,rest,valid,Rules.ok,Scan.read,seq,Assembly.neg,arrow,
    bottom,clauseAt,Assembly.conj,Plan.subAddress,equals,contextAt,address,widthAt,Plan.subWidth,
    cons,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,numberSubst,templateSub]

theorem applySchema (w x a i c : Term n) :
    B.schema.subst (args w x a i c) = B.law w x a i c := by
  unfold schema
  rw [subLaw]
  rfl

def localInputs : List (Formula 2) := [permitted (head (.var 0)) (rest (.var 0))
    (head (.var 1)) (rest (.var 1))]

def localRow :=
  HistoryRow B.language localInputs
    (B.widthAt (head (.var 0)) (rest (.var 0)))
    (cons (B.clauseAt (head (.var 0)) (rest (.var 0)) (head (.var 1)) (rest (.var 1)))
      (B.contextAt (head (.var 0)) (rest (.var 0)))) bottom

def generate (r : B.localRow) (w x a i : Term n) (ok : Proof Δ (permitted w x a i)) :
    Proof Δ (B.valid w x a i (.ternary (programFor (introCode r.code)) a i (cons w x))) := by
  have h : Proof [] (B.schema.subst (inputs (.var 0) (.var 1) (introCode r.code))) := by
    rw [inputs,applySchema]
    exact .impIntro (HistoryRow.discharge r).check
  have v := specialize (Δ := Δ) B.free _ h w x a i
  rw [applySchema] at v
  exact v.impElim ok
end Layout

end Compiler
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode