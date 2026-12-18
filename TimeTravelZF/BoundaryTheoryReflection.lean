import TimeTravelZF.BoundaryTheory
import TimeTravelZF.TupleReflection

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory
open Coding Arithmetic Arithmetic.Stopping Arithmetic.PRLogic

/-- Only the proof predicate changes. The number parameters and set-theoretic
translation use the same order of binders as the ZF case. -/
def packed {m : Nat} (ts : List (Term m)) : Term m :=
  ts.foldl (fun b t => .binary .nodeCode t b) .zero

theorem packed_eval {m : Nat} (ts : List (Term m)) (ρ : Fin m → Nat) :
    (packed ts).eval ρ = tupleCode (ts.map (Term.eval ρ)) := by
  have step (us : List (Term m)) :
      (packed us.reverse).eval ρ = tupleCode (us.reverse.map (Term.eval ρ)) := by
    induction us with
    | nil => rfl
    | cons x xs ih =>
      have eq : packed (xs.reverse ++ [x]) = .binary .nodeCode x (packed xs.reverse) := by
        simp [packed,List.foldl_append]
      rw [List.reverse_cons,eq,Term.eval_binary,ih,Program.eval_nodeCode,List.map_append,
        List.map_singleton,tupleCode_snoc]
  simpa only [List.reverse_reverse] using step ts.reverse

def premise (n k : Nat) (a : Signed.Formula) : Formula (k+1) :=
  .eq (.binary (check n) (.var 0)
    (.binary .conclusionAt (.numeral a.code) (packed (Reflection.variables k)))) .one

def matrix (n k : Nat) (a : Signed.Formula) : Formula k :=
  .all (.imp (premise n k a) (NumberTerms.formula (Reflection.variables k) a))

def reflection (n k : Nat) (a : Signed.Formula) : Formula 0 :=
  Formula.close k (matrix n k a)

theorem reflection_zero (k : Nat) (a : Signed.Formula) :
    reflection 0 k a = Reflection.instanceAt k a := rfl

theorem check_sentence (n p : Nat) (A : ZF.Formula) :
    (check n).eval (two p A.code) = 1 ↔ ∃ d : ZF.Script, d.code = p ∧ proves n d A = true := by
  rw [checkOK]
  constructor
  · rintro ⟨d,B,h,e,ok⟩
    have eq : B = A := Option.some.inj ((ZF.Formula.decode_some.mpr e).symm.trans
      (ZF.Formula.decode_code A))
    exact ⟨d,h,eq ▸ ok⟩
  · rintro ⟨d,h,ok⟩
    exact ⟨d,A,h,rfl,ok⟩

theorem matrix_iff (n k : Nat) (a : Signed.Formula) (scope : a.arity ≤ k) (ρ : Fin k → Nat) :
    (matrix n k a).Holds ρ ↔ ∀ d : ZF.Script,
      proves n d (ZF.Omega.sentence a (List.ofFn ρ)) = true → a.Holds (List.ofFn ρ) := by
  have len : a.arity ≤ (List.ofFn ρ).length := by simpa using scope
  have vars (p : Nat) :
      (Reflection.variables k).map (Term.eval (Fin.cases p ρ)) = List.ofFn ρ := by
    rw [Reflection.variables,List.map_ofFn]
    rfl
  simp only [matrix,premise,Formula.Holds,Term.eval_binary,Term.eval_numeral,
    NumberTerms.eval_formula,packed_eval,vars,Program.eval_conclusionAt,ZF.tupleConclusion_eq a _ len]
  change (∀ p, (check n).eval (two p (ZF.Omega.sentence a (List.ofFn ρ)).code) = 1 →
    a.Holds (List.ofFn ρ)) ↔ _
  simp only [check_sentence]
  constructor
  · exact fun h d ok => h d.code ⟨d,rfl,ok⟩
  · rintro h p ⟨d,_,ok⟩
    exact h d ok

theorem reflection_iff (n k : Nat) (a : Signed.Formula) (scope : a.arity ≤ k) :
    (reflection n k a).Holds Fin.elim0 ↔ ∀ xs : List Nat, xs.length = k →
      ∀ d : ZF.Script, proves n d (ZF.Omega.sentence a xs) = true → a.Holds xs := by
  rw [reflection,Formula.holds_close]
  simp only [matrix_iff n k a scope]
  constructor
  · intro h xs len
    subst k
    simpa only [List.ofFn_getElem] using h (fun i : Fin xs.length => xs[i.val])
  · intro h ρ
    exact h (List.ofFn ρ) List.length_ofFn

end TimeTravelZF.Inaccessible.Theory
