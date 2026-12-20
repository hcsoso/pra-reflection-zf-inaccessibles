import TimeTravelZF.CertificateEquationResult

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base.Equations
open PRLogic Program Stopping Coding Scan.MP PRA
variable {n m k j : Nat} {y : Term n}

theorem positiveTerm (t : Term n) : term t ≠ 0 := by
  cases t <;> rw [term] <;> exact node_ne_nil _ _

theorem zeroValue (m vs j : Nat) :
    outcome m (program (.zero m)) vs j = if j = 0 then literal else 0 := by
  simp [outcome,program]

theorem succValue (vs j : Nat) : outcome 1 (program .succ) vs j = 0 := by
  simp [outcome,program]

theorem projValue (i : Fin m) (xs : Fin m → Term n) (j : Nat) :
    outcome m (program (.proj i)) (Expression.terms xs) j =
      if j = 1 then term (xs i) else 0 := by
  by_cases h : j = 0
  · subst j; simp [outcome,program]
  · simp [outcome,program,h,vectorRead]

theorem compValue (f : Program k) (gs : Arguments m k) (xs : Fin m → Term n) (j : Nat) :
    outcome m (program (.comp f gs)) (Expression.terms xs) j =
      if j = 2 then term (.app f (argumentTerms xs gs)) else 0 := by
  by_cases h : j = 0
  · subst j; simp [outcome,program]
  by_cases e : j = 1
  · subst j; simp [outcome,program]
  simp [outcome,program,h,e,mapTerms,termApp]

def recursiveRhs (f : Program m) (g : Program (m+2)) (xs : Fin m → Term n) (t : Term n) :=
  Term.app g (Fin.cases t (Fin.cases (.app (.recNat f g) (Fin.cases t xs)) xs))

theorem recValue (f : Program m) (g : Program (m+2)) (a : Term n)
    (xs : Fin m → Term n) (j : Nat) :
    outcome (m+1) (program (.recNat f g)) (Expression.terms (Fin.cases a xs)) j =
      if j = 3 then (if term a = literal then term (.app f xs) else 0)
      else if j = 4 then
        (if term a = TI.unaryApp (program .succ) (cut (term a)) then
          nextCode (m+1) (program (.recNat f g)) (Expression.terms (Fin.cases a xs)) else 0)
      else 0 := by
  by_cases h : j < 3
  · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [outcome,program]
  have u : j ≠ 0 := by omega
  have v : j ≠ 1 := by omega
  have w : j ≠ 2 := by omega
  simp [outcome,program,u,v,w,vectorCons,termApp]
  rfl

theorem nextValue (f : Program m) (g : Program (m+2)) (xs : Fin m → Term n) (t : Term n) :
    nextCode (m+1) (program (.recNat f g)) (Expression.terms (Fin.cases (.unary .succ t) xs)) =
      term (recursiveRhs f g xs t) := by
  have e : term (Term.unary .succ t) = TI.unaryApp (program .succ) (term t) := rfl
  simp only [nextCode,vectorCons,e,cut,TI.unaryApp,program,fstNode,sndNode]
  rfl

theorem cutSucc (t : Term n) :
    term (.unary .succ t) = TI.unaryApp (program .succ) (cut (term (.unary .succ t))) := by
  have e : term (Term.unary .succ t) = TI.unaryApp (program .succ) (term t) := rfl
  simp only [e,cut,TI.unaryApp,fstNode,sndNode]

theorem active {P : Prop} [Decidable P] {z : Nat}
    (e : (if P then z else 0) = term y) : P ∧ z = term y := by
  split at e
  next h => exact ⟨h,e⟩
  next => exact False.elim (positiveTerm _ e.symm)

theorem recInverse (f : Program m) (g : Program (m+2)) (a : Term n) (xs : Fin m → Term n)
    (e : outcome (m+1) (program (.recNat f g)) (Expression.terms (Fin.cases a xs)) j = term y) :
    ∃ h : Equation (.eq (.app (.recNat f g) (Fin.cases a xs)) y), j = equation h := by
  rw [recValue] at e
  split at e
  next eq =>
    obtain ⟨z,r⟩ := active e
    have a0 := termUnique a .zero (z.trans zeroTerm.symm)
    have ey := termUnique _ _ r
    subst a y
    exact ⟨.recZero f g xs,eq⟩
  next =>
    obtain ⟨eq,u⟩ := active e
    obtain ⟨z,r⟩ := active u
    obtain ⟨t,rfl,_⟩ := succShape _ z
    rw [nextValue] at r
    have ey := termUnique _ _ r
    subst y
    exact ⟨.recSucc f g xs t,eq⟩

theorem inverse (x : Term n) (e : R (term x) j = term y) :
    ∃ h : Equation (.eq x y), j = equation h := by
  cases x with
  | var i => rw [term,rejectVar] at e; exact False.elim (positiveTerm _ e.symm)
  | app f xs =>
    rw [termApp,resultApp] at e
    cases f with
    | zero m =>
      rw [zeroValue] at e
      obtain ⟨eq,r⟩ := active e
      have h := termUnique y .zero (r.symm.trans zeroTerm.symm)
      subst y
      exact ⟨.zero xs,eq⟩
    | succ => rw [succValue] at e; exact False.elim (positiveTerm _ e.symm)
    | proj i =>
      rw [projValue] at e
      obtain ⟨eq,r⟩ := active e
      have h := termUnique _ _ r
      subst y
      exact ⟨.proj i xs,eq⟩
    | comp f gs =>
      rw [compValue] at e
      obtain ⟨eq,r⟩ := active e
      have h := termUnique _ _ r
      subst y
      exact ⟨.comp f gs xs,eq⟩
    | @recNat m f g =>
      have u : ∃ (a : Term n) (ys : Fin m → Term n), xs = Fin.cases a ys := by
        refine ⟨xs 0,fun i => xs i.succ,?_⟩
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      obtain ⟨a,ys,rfl⟩ := u
      exact recInverse f g a ys e

end TimeTravelZF.Arithmetic.Certificate.Base.Equations