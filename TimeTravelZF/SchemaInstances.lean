import TimeTravelZF.SchemaAssembly
import TimeTravelZF.SchemaProgram

/-! Both schemas also quantify over a base set. Strip that quantifier
from the numerical template and reuse the same proof constructor once
more. The two remaining programs receive the matrix and parameter count
and must return a singleton proof at depth k+1. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Schema
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation Clause

def templateOf (f : Program 1) := f.apply₁ (.proj 0 : Program 2)

theorem sep_template : TemplateOK separationTemplate (templateOf separationCode) := by
  intro A k
  rw [templateOf, app₁, project, first₂, eval_separationCode]

theorem rep_template : TemplateOK replacementTemplate (templateOf replacementCode) := by
  intro A k
  rw [templateOf, app₁, project, first₂, eval_replacementCode]

def inside : Formula → Formula
  | .neg (.ex (.neg B)) => B
  | B => B

def base (p : Program 2) := bodyP (bodyP (bodyP p))

theorem base_eval {p : Program 2} {ρ : Fin 2 → Nat} {A : Formula}
    (h : p.eval ρ = A.all.code) : (base p).eval ρ = A.code := by
  simp only [base, eval_bodyP, h, Formula.all, Formula.code, body_node]

def AtBase (arity : Nat) (T : Formula → Formula) (f : Program 2) : Prop :=
  ∀ {k : Nat} {A : Formula}, A.Scoped (k+arity) →
    Realizes (f.eval (two A.code k)) (k+1) [(image (inside (T A))).neg]

theorem body_ok {p f : Program 2} {T : Formula → Formula} {arity : Nat}
    (ht : TemplateOK T p) (shape : ∀ A, T A = (inside (T A)).all)
    (hf : AtBase arity T f) : BodyOK arity T (addBinder (base p) f) := by
  intro k A sc
  have h := (ht A k).trans (congrArg Formula.code (shape A))
  exact (show Realizes _ k [(image (T A)).neg] from by
    rw [shape A]
    exact addBinder_ok (base_eval h) (hf sc))

def family (code : Program 1) (f : Program 2) :=
  let p := templateOf code
  assemble p (addBinder (base p) f)

theorem sep_ok {f : Program 2} (h : AtBase 1 separationTemplate f) :
    SchemaOK .separation (family separationCode f) :=
  separation_ok sep_template (body_ok sep_template (fun _ => rfl) h)

theorem rep_ok {f : Program 2} (h : AtBase 2 replacementTemplate f) :
    SchemaOK .replacement (family replacementCode f) :=
  replacement_ok rep_template (body_ok rep_template (fun _ => rfl) h)

def compiled (s r : Program 2) :=
  builder substitution (family separationCode s) (family replacementCode r)

theorem base_prefix {s r : Program 2} (hs : AtBase 1 separationTemplate s)
    (hr : AtBase 2 replacementTemplate r) {p : Nat}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let c := compiled s r
    let n := (budgetWith c).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith c)).eval (three i n p))) = 1 :=
  schema_prefix (sep_ok hs) (rep_ok hr) ok i

end TimeTravelZF.Aux.Replay.Numeric.Source.Schema
