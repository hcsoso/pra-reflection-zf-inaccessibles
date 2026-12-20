import TimeTravelZF.CertificateTargetTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Target
open Program Stopping Coding Indexed PRLogic

def atomStepFor (t : P) := choose 0 (wrapP 1 (pair (t.apply₂ l W) (t.apply₂ r W)))
  (wrapP 3 (pair (wrapP 1 (pair
    (binary (program .sub) (t.apply₂ r W) (t.apply₂ l W)) (c Base.Equations.literal)))
    (c (node 0 0))))
def atomStep := atomStepFor termP
def atomP := scan atomStep
def atom (x d : Nat) := atKey atomStep x d
def formStepFor (a : P) := choose 0 (a.apply₂ raw W)
  (choose 1 (wrapP 3 (pair (fetch raw W) (c (node 0 0))))
    (choose 2 (wrapP 2 (pair (fetch l W) (fetch r W)))
      (wrapP 5 (fetch raw (succ.apply₁ W)))))
def formStep := formStepFor atomP
def formP := scan formStep
def F (x d : Nat) := atKey formStep x d

theorem atomNodeFor (t : P) (i a b d : Nat) : atKey (atomStepFor t) (node i (Coding.pair a b)) d =
    if i = 0 then node 1 (node (t.eval (two a d)) (t.eval (two b d)))
    else node 3 (node (node 1 (node (TI.binaryApp (program .sub) (t.eval (two b d)) (t.eval (two a d)))
      Base.Equations.literal)) (node 0 0)) := by
  rw [evalScan]
  change (choose 0 _ _).eval (env (atomStepFor t) _ _) = _
  simp only [choice,wrapEq,pairEq,binaryEq,app₂,cEq,leftAt,rightAt,width]

theorem atomNode (i a b d : Nat) : atom (node i (Coding.pair a b)) d =
    if i = 0 then node 1 (node (T a d) (T b d))
    else node 3 (node (node 1 (node (TI.binaryApp (program .sub) (T b d) (T a d))
      Base.Equations.literal)) (node 0 0)) :=
  atomNodeFor termP i a b d

theorem formNodeFor (u : P) (i x d : Nat) :
    atKey (formStepFor u) (node i x) d =
      if i = 0 then u.eval (two x d)
      else if i = 1 then node 3 (node (atKey (formStepFor u) x d) (node 0 0))
      else if i = 2 then node 2 (node (atKey (formStepFor u) (unpair x).1 d) (atKey (formStepFor u) (unpair x).2 d))
      else node 5 (atKey (formStepFor u) x (d+1)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  have binder : (fetch raw (succ.apply₁ W)).eval
      (env (formStepFor u) (node i (Coding.pair a b)) d) = atKey (formStepFor u) (Coding.pair a b) (d+1) :=
    lookup (rawAt _ _ _ _) ((Symbol.succEval _ _).trans (congrArg Nat.succ (width _ _ _)))
      (deeper _ (right_lt_node _ _))
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ _))).eval (env (formStepFor u) _ _) = _
  simp only [choice,wrapEq,pairEq,cEq,app₂,rawAt,width,previous,previousL,previousR,
    binder,unpair_pair]

theorem formNode (i x d : Nat) :
    F (node i x) d =
      if i = 0 then atom x d
      else if i = 1 then node 3 (node (F x d) (node 0 0))
      else if i = 2 then node 2 (node (F (unpair x).1 d) (F (unpair x).2 d))
      else node 5 (F x (d+1)) :=
  formNodeFor atomP i x d

variable {n d : Nat} {xs : List (Term n)}

theorem slotsUnder (ok : Slots xs d) : Slots (NumberTerms.under xs) (d+1) := by
  intro i lt
  cases i with
  | zero => simp [NumberTerms.under,List.getD,term,v]
  | succ i =>
    simp only [NumberTerms.under,List.length_cons,List.length_map,Nat.succ_lt_succ_iff] at lt
    have h := ok i lt
    simp only [List.getD,List.getElem?_eq_getElem lt,Option.getD_some] at h
    have mem : i < (xs.map (Term.rename Fin.succ)).length := by simpa using lt
    simp only [NumberTerms.under,List.getD,List.getElem?_cons_succ,List.getElem?_eq_getElem mem,
      Option.getD_some,List.getElem_map]
    change term (Term.rename Fin.succ xs[i]) = _
    rw [← Shift.zeroInsert n,← Shift.mapTerm,h]
    simp only [v,Nat.succ_lt_succ_iff]
    split <;> rw [Shift.varValue] <;> simp

theorem slotsRoot (m : Nat) : Slots (Reflection.variables m) 0 := by
  intro i lt
  simp only [Reflection.variables,List.length_ofFn] at lt
  have mem : i < (Reflection.variables m).length := by simpa [Reflection.variables] using lt
  simp only [List.getD,List.getElem?_eq_getElem mem,Option.getD_some]
  simp [Reflection.variables,term,v]

theorem atomEq (ok : Slots xs d) (a : Signed.Atom) (lt : a.arity ≤ xs.length) :
    atom a.code d = formula (NumberTerms.atom xs a) := by
  cases a with
  | eq x y | lt x y =>
    rw [Signed.Atom.arity] at lt
    rw [Signed.Atom.code,atomNode,termEq ok x (Nat.le_trans (Nat.le_max_left _ _) lt),
      termEq ok y (Nat.le_trans (Nat.le_max_right _ _) lt)]
    rfl

theorem formulaEq (ok : Slots xs d) (A : Signed.Formula) (lt : A.arity ≤ xs.length) :
    F A.code d = formula (NumberTerms.formula xs A) := by
  induction A generalizing n d with
  | atom a => rw [Signed.Formula.code,formNode]; exact atomEq ok a lt
  | neg a ih => rw [Signed.Formula.code,formNode,ih ok lt]; rfl
  | conj a b l r =>
    rw [Signed.Formula.arity] at lt
    rw [Signed.Formula.code,formNode,unpair_pair,l ok (Nat.le_trans (Nat.le_max_left _ _) lt),
      r ok (Nat.le_trans (Nat.le_max_right _ _) lt)]
    rfl
  | ex a ih =>
    have bound : a.arity ≤ (NumberTerms.under xs).length := by
      rw [Signed.Formula.arity] at lt
      simp only [NumberTerms.under,List.length_cons,List.length_map]
      omega
    rw [Signed.Formula.code,formNode,ih (slotsUnder ok) bound]
    rfl

theorem rootEq (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    formP.eval (two A.code 0) = formula (NumberTerms.formula (Reflection.variables m) A) :=
  formulaEq (slotsRoot m) A (by simpa [Reflection.variables] using ok)

end TimeTravelZF.Arithmetic.Certificate.Target