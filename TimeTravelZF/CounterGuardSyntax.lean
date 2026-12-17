import TimeTravelZF.CounterBoundChild
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

variable {u : Signed.Term} {δ : Signed.Formula} {k : Nat}

/-- The new variable is the candidate, never a variable of its own bound. -/
def shiftTerm : Signed.Term → Signed.Term
  | .var i => .var (i+1)
  | .zero => .zero
  | .succ a => .succ (shiftTerm a)
  | .add a b => .add (shiftTerm a) (shiftTerm b)
  | .mul a b => .mul (shiftTerm a) (shiftTerm b)

def guard (u : Signed.Term) := Signed.Formula.atom (.lt (.var 0) (shiftTerm u))
def body (u : Signed.Term) (δ : Signed.Formula) := (guard u).conj δ
def bounded (u : Signed.Term) (δ : Signed.Formula) := (body u δ).ex

theorem shiftWidth (u : Signed.Term) : max 1 (shiftTerm u).arity = u.arity+1 := by
  induction u <;> simp only [shiftTerm,Signed.Term.arity] <;> omega

theorem width (u : Signed.Term) (δ : Signed.Formula) :
    (body u δ).arity = max (u.arity+1) δ.arity := by
  simp only [body,guard,Signed.Formula.arity,Signed.Atom.arity,Signed.Term.arity,Nat.zero_add,shiftWidth]

theorem shiftValue (u : Signed.Term) (k j : Nat) :
    ZF.Omega.value k j (shiftTerm u) = ZF.Omega.value (k+1) j u := by
  induction u generalizing k j with
  | var i =>
    simp only [shiftTerm,ZF.Omega.value]
    rw [show i+1+k = i+(k+1) by omega]
  | zero => rfl
  | succ _ ih => simp only [shiftTerm,ZF.Omega.value,ih]
  | add _ _ l r | mul _ _ l r =>
    simp only [shiftTerm,ZF.Omega.value,l,r]

theorem shiftExpr (xs : List (Term n)) (u : Signed.Term) :
    NumberTerms.expr (NumberTerms.under xs) (shiftTerm u) = rise (NumberTerms.expr xs u) := by
  induction u with
  | var i =>
    simp only [shiftTerm,NumberTerms.expr,NumberTerms.under,List.getD,List.getElem?_cons_succ,
      List.getElem?_map,rise]
    cases xs[i]? <;> simp [Term.rename_zero]
  | zero => exact (Term.rename_zero _).symm
  | succ _ ih => simp only [shiftTerm,NumberTerms.expr,ih,rise,Term.rename_unary]
  | add _ _ l r | mul _ _ l r =>
    simp only [shiftTerm,NumberTerms.expr,l,r,rise,Term.rename_binary]

theorem asGuard (xs : List (Term n)) (u : Signed.Term) (δ : Signed.Formula) :
    NumberTerms.formula (NumberTerms.under xs) (body u δ) =
      Search.guarded (NumberTerms.expr xs u) (NumberTerms.formula (NumberTerms.under xs) δ) := by
  unfold body guard
  rw [NumberTerms.formula,NumberTerms.formula,NumberTerms.atom,shiftExpr]
  rfl

theorem exprSub (σ : Fin n → Term m) (xs : List (Term n)) (u : Signed.Term) :
    (NumberTerms.expr xs u).subst σ = NumberTerms.expr (xs.map (Term.subst σ)) u := by
  induction u with
  | var i =>
    simp only [NumberTerms.expr,List.getD,List.getElem?_map]
    cases xs[i]? <;> simp
  | zero => exact Term.subst_zero _
  | succ _ ih => simp only [NumberTerms.expr,Term.subst_unary,ih]
  | add _ _ l r | mul _ _ l r => simp only [NumberTerms.expr,Term.subst_binary,l,r]

theorem underSub (σ : Fin n → Term m) (xs : List (Term n)) :
    (NumberTerms.under xs).map (Term.subst (Specialize.lift σ)) =
      NumberTerms.under (xs.map (Term.subst σ)) := by
  unfold NumberTerms.under
  rw [List.map_cons,List.map_map,List.map_map]
  refine congrArg (List.cons (Term.var 0)) ?_
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,Term.subst_rename,Specialize.renameAfter]
  rfl

theorem formulaSub (σ : Fin n → Term m) (xs : List (Term n)) (δ : Signed.Formula) :
    (NumberTerms.formula xs δ).subst σ = NumberTerms.formula (xs.map (Term.subst σ)) δ := by
  induction δ generalizing m n with
  | atom a =>
    cases a <;> simp only [NumberTerms.formula,NumberTerms.atom,Formula.neg,Formula.subst,
      Term.subst_binary,Term.subst_zero,exprSub]
  | neg _ ih => simp only [NumberTerms.formula,Formula.neg,Formula.subst,ih]
  | conj _ _ l r => simp only [NumberTerms.formula,Formula.subst,l,r]
  | ex a ih =>
    rw [NumberTerms.formula,Formula.subst,NumberTerms.formula]
    exact congrArg Formula.ex ((ih (Specialize.lift σ) (NumberTerms.under xs)).trans
      (congrArg (fun ys => NumberTerms.formula ys a) (underSub σ xs)))

theorem instanceEq (xs : List (Term n)) (δ : Signed.Formula) (i : Term n) :
    (NumberTerms.formula (NumberTerms.under xs) δ).instantiate i =
      NumberTerms.formula (i :: xs) δ := by
  rw [Formula.instantiate,formulaSub,NumberTerms.under,List.map_cons,List.map_map]
  have e : Term.subst (Fin.cases i Term.var) ∘ Term.rename Fin.succ = (id : Term n → Term n) :=
    funext (fun x => dropRise x i)
  rw [e,List.map_id]
  rfl

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
