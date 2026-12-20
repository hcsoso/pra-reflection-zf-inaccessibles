import TimeTravelZF.CertificateMenuSub

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MenuFormula
open Program Stopping Coding PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Transfer
open Pattern (eval consEval numeralEval)
open Aux

variable {n r : Nat}

theorem recover (xs : List (Term n)) :
    (Reflection.variables xs.length).map
      (Term.subst ((Term.zero :: xs).get)) = xs := by
  apply List.ext_getElem
  · simp [Reflection.variables]
  · intro i h k
    simp only [List.getElem_map,Reflection.variables,List.getElem_ofFn,Term.subst]
    rfl

def compose (b d g : Term r) :=
  Term.binary MenuSub.applyList (ChainCode.translate .zero b d)
    (cons (.numeral (term (Term.zero : Term 2))) g)

theorem formulaEq {ρ : Fin r → Nat} {b t g : Term r} {B : F} {d : Nat}
    {xs : List (Term 2)} (fit : B.num ≤ xs.length + d)
    (hb : eval ρ b = formulaCode B) (ht : eval ρ t = d)
    (hg : eval ρ g = listCode term xs) :
    eval ρ (compose b t g) = term (Specialize.formula xs d B) := by
  have h : B.num ≤ (Reflection.variables xs.length).length + d := by
    simpa [Reflection.variables] using fit
  have hz : eval ρ .zero = 0 := rfl
  rw [compose,TupleCode.binaryEval,ChainCode.translateEq (InstanceCode.full xs.length) h hz hb ht,
    consEval,numeralEval,hg,← listCode_cons]
  refine (MenuSub.applyListEq (Term.zero :: xs)
    (Specialize.formula (Reflection.variables xs.length) d B)).trans ?_
  rw [Specialize.formulaSubst,recover]

variable {ρ : Fin r → Nat} {u a j g i : Term r} {m l : Nat} {A : Signed.Formula}
  {xs : List (Term 2)} {x : Term 2}

def schema (u a j : Term r) := Term.binary (AuxCode.wrap 11) j (.binary AuxCode.base u a)

theorem schemaEq (hu : eval ρ u = m) (ha : eval ρ a = A.code) (hj : eval ρ j = l) :
    eval ρ (schema u a j) = formulaCode (Specialize.schema A m l) := by
  rw [schema,TupleCode.binaryEval,TupleCode.binaryEval,hu,ha,hj,AuxCode.baseEq,AuxCode.numbersEq]
  rfl

def principal (u a j g : Term r) := compose (schema u a j) .one g
def instanceAt (u a j g i : Term r) := compose (schema u a j) .zero (cons i g)

theorem principalEq (ok : A.arity ≤ m) (len : m ≤ xs.length + 1 + l)
    (hu : eval ρ u = m) (ha : eval ρ a = A.code) (hj : eval ρ j = l)
    (hg : eval ρ g = listCode term xs) :
    eval ρ (principal u a j g) = term (Specialize.principal A m l xs) :=
  formulaEq (ChainCode.schemaNum A ok len) (schemaEq hu ha hj) rfl hg

theorem instanceEq (ok : A.arity ≤ m) (len : m ≤ xs.length + 1 + l)
    (hu : eval ρ u = m) (ha : eval ρ a = A.code) (hj : eval ρ j = l)
    (hg : eval ρ g = listCode term xs) (hi : eval ρ i = term x) :
    eval ρ (instanceAt u a j g i) = term (Specialize.instanceAt A m l xs x) := by
  have e : eval ρ (cons i g) = listCode term (x :: xs) := by
    rw [consEval,hi,hg,listCode_cons]
  exact formulaEq (d := 0) (ChainCode.schemaNum A ok len) (schemaEq hu ha hj) rfl e

theorem savedFit (m l : Nat) (x : Term 2) :
    m ≤ (Specialize.saved m l x).length + 1 + l := by
  rw [Specialize.saved,List.length_map,List.length_range]
  omega

end TimeTravelZF.Arithmetic.Certificate.MenuFormula
