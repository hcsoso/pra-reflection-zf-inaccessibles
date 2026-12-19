import TimeTravelZF.BoundaryTILiteralReturn
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

variable {m : Nat}

theorem plugSubst (σ : Fin n → Term m) (d : Nat) (i : Term n) (j : Nat) :
    (plug d i j).subst σ = plug d (i.subst σ) j := by
  unfold plug
  split
  · simp only [val,Term.subst_binary,Term.subst_zero]
  split <;> simp only [val,numeral,Term.subst_binary,Term.subst_zero,Term.subst_unary]

theorem termSubst (σ : Fin n → Term m) (d : Nat) (i : Term n) (a : Num) :
    (term d i a).subst σ = term d (i.subst σ) a := by
  induction a <;> simp only [term,plugSubst,tagTerm,joinCode,Term.subst_binary,Term.subst_zero,
    numberSubst, *]

theorem formulaSubst (σ : Fin n → Term m) (i : Term n) (d : Nat) (A : F) :
    (formula i d A).subst σ = formula (i.subst σ) d A := by
  induction A generalizing d <;> simp only [formula,termSubst,tagTerm,joinCode,Term.subst_binary,
    numberSubst, *]

def bodyCode (A : F) := Travel.Inputs.Test.term (formula (Term.var (n := 1) 0) 0 A)

def compile (A : F) (i : Term n) :
    Proof Δ (.eq (.unary (bodyCode A) i) (formula i 0 A)) := by
  have h := Test.termEq (Δ := Δ) (Fin.cases i Fin.elim0) (formula (.var 0) 0 A)
  rw [formulaSubst] at h
  exact h

def conform (A : F) (k : Nat) :
    Proof Δ (.eq (.unary (bodyCode A) (.numeral k))
      (val (form (A.instN (Rows.count k))))) :=
  (compile A _).eqTrans (instanceQuote k A).symmEq

def conforms (A B : F) (w g i : Term n) :=
  Formula.imp (promise A B w g) (.eq (Walk.code w (.unary (bodyCode A) i))
    (Walk.code (Env.extended true g i) (val (form B))))

def compiledInPRA (A B : F) :
    Proof (n := 0) [] (.all (.all (.all (conforms A B (.var 2) (.var 1) (.var 0))))) := by
  refine .allIntro (.allIntro (.allIntro (.impIntro ?_)))
  exact (mapTwo (Walk.run true) (compile A _) (.refl _)).eqTrans
    (returnBody (A := A) (B := B) (w := .var 2) (g := .var 1) (.var 0)
      (.logical (.premise .zero)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
