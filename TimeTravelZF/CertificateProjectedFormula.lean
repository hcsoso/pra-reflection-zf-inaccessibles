import TimeTravelZF.CertificateProjectedTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Projected
open Program Stopping Coding Indexed PRLogic Scan.MP
open Inaccessible.Induction

def atomP := scan (Target.atomStepFor termP)
def atom (x d : Nat) := atKey (Target.atomStepFor termP) x d
def formP := scan (Target.formStepFor atomP)
def F (x d : Nat) := atKey (Target.formStepFor atomP) x d
theorem atomNode (i a b d : Nat) : atom (node i (Coding.pair a b)) d =
    if i = 0 then node 1 (node (T a d) (T b d))
    else node 3 (node (node 1 (node (TI.binaryApp (program .sub) (T b d) (T a d))
      Base.Equations.literal)) (node 0 0)) :=
  Target.atomNodeFor termP i a b d

theorem formNode (i x d : Nat) :
    F (node i x) d =
      if i = 0 then atom x d
      else if i = 1 then node 3 (node (F x d) (node 0 0))
      else if i = 2 then node 2 (node (F (unpair x).1 d) (F (unpair x).2 d))
      else node 5 (F x (d+1)) :=
  Target.formNodeFor atomP i x d

variable {n d : Nat} {xs : List (Term n)}

theorem atomEq (ok : Slots xs d) (a : Signed.Atom) (lt : a.arity ≤ xs.length) :
    atom a.code d = formula (NumberTerms.atom xs a) := by
  cases a with
  | eq x y | lt x y =>
    rw [Signed.Atom.arity] at lt
    simp only [Signed.Atom.code,atomNode,reduceCtorEq,↓reduceIte,termEq ok x (Nat.le_trans (Nat.le_max_left _ _) lt),
      termEq ok y (Nat.le_trans (Nat.le_max_right _ _) lt)]
    rfl

theorem formulaEq (h : d < n) (ok : Slots xs d) (A : Signed.Formula) (lt : A.arity ≤ xs.length) :
    F A.code d = formula (NumberTerms.formula xs A) := by
  induction A generalizing n d with
  | atom a => simp only [Signed.Formula.code,formNode,↓reduceIte]; exact atomEq ok a lt
  | neg a ih => simp only [Signed.Formula.code,formNode,reduceCtorEq,↓reduceIte,ih h ok lt]; rfl
  | conj a b l r =>
    rw [Signed.Formula.arity] at lt
    simp only [Signed.Formula.code,formNode,reduceCtorEq,↓reduceIte,unpair_pair,l h ok (Nat.le_trans (Nat.le_max_left _ _) lt),
      r h ok (Nat.le_trans (Nat.le_max_right _ _) lt)]
    rfl
  | ex a ih =>
    have bound : a.arity ≤ (NumberTerms.under xs).length := by
      rw [Signed.Formula.arity] at lt
      simp only [NumberTerms.under,List.length_cons,List.length_map]
      omega
    simp only [Signed.Formula.code,formNode,reduceCtorEq,↓reduceIte,ih (Nat.succ_lt_succ h) (slotsUnder ok h) bound]
    rfl


theorem length (x : Term n) (i : Nat) : (Answers.vector i x).length = i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Answers.vector,List.length_cons,ih]

theorem atTuple (A : Signed.Formula) (j : Nat) :
    formP.eval (two A.code 0) = formula (ClaimCode.truth A j) := by
  have e : (ClaimCode.vars A j).length = A.arity := length _ _
  refine formulaEq (xs := ClaimCode.vars A j) (d := 0) (by omega) ?_ A (Nat.le_of_eq e.symm)
  intro i lt
  rw [e] at lt
  rw [ClaimCode.vars,ClaimCode.getVector _ lt,v,ite_eq_right (Nat.not_lt_zero i),Nat.sub_zero]
  exact (ClaimCode.readEq (0 : Fin (j+3)) i).symm

end TimeTravelZF.Arithmetic.Certificate.Projected