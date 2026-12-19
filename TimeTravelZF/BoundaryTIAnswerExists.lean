import TimeTravelZF.BoundaryTIAnswers
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

def possible (xs : List (Term n)) (q : Term n) (s : Bool) (A : Signed.Formula) :=
  Formula.ex (reply (xs.map rise) (rise q) (.var 0) s A)

theorem substHolds (σ : Fin n → Term m) (xs : List (Term n)) (s : Bool) (a : Signed.Formula) :
    (holds xs s a).subst σ = holds (xs.map (Term.subst σ)) s a := by
  cases s <;> simp [holds,Formula.neg,Formula.subst,substFormula]

theorem openReply (xs : List (Term n)) (q r : Term n) (s : Bool) (A : Signed.Formula) :
    (reply (xs.map rise) (rise q) (.var 0) s A).instantiate r = reply xs q r s A := by
  have back : (xs.map rise).map (Term.subst (Fin.cases r Term.var)) = xs := by
    simp only [List.map_map,Function.comp_def,dropRise]
    simp
  cases s <;> cases A <;>
    simp only [reply,Formula.instantiate,Formula.neg,Formula.subst,Term.subst_zero,
      substHolds,List.map_cons,back,dropRise,Term.subst,Fin.cases_zero]

def respond {s : Bool} (r : Term n) (h : Proof Δ (reply xs q r s A)) :
    Proof Δ (possible xs q s A) := by
  refine .exIntro r ?_
  rw [openReply]
  exact h

def choose (no : Proof Δ (holds xs false (.conj A B))) (q : Term n) :
    Proof Δ (possible xs q false (.conj A B)) := by
  let P := NumberTerms.formula xs A
  refine TreeScan.Orient.split P ?_ ?_
  · have bad : Proof (P :: Δ) (holds xs false B) :=
      .impIntro (.impElim (PRA.under _ (PRA.under P no)) (.conjIntro
        (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    exact respond .one (.conjIntro
      (.impIntro (.absurd (.impElim (.succNotZero _) assumeEq))) (.impIntro (PRA.under _ bad)))
  · exact respond .zero (.conjIntro
      (.impIntro (.logical (.premise (.succ .zero))))
      (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl _)))))

def answer (q : Term n) (s : Bool) (a : Signed.Formula) (yes : Proof Δ (holds xs s a)) :
    Proof Δ (possible xs q s a) := by
  cases a with
  | atom d => exact respond .zero yes
  | neg a =>
    cases s with
    | true => exact respond .zero yes
    | false =>
      exact respond .zero (.impElim (.peirce (B := .falsum))
        (.impIntro (.absurd (.impElim (PRA.under _ yes) (.logical (.premise .zero))))))
  | conj a b =>
    cases s with
    | true => exact respond .zero yes
    | false => exact choose yes q
  | ex a =>
    cases s with
    | true => exact yes
    | false =>
      refine respond .zero (.impIntro (.impElim (PRA.under _ yes) (.exIntro q ?_)))
      rw [openChild]
      exact .logical (.premise .zero)

def clause (xs : List (Term n)) (q : Term n) (s : Bool) (a : Signed.Formula) :
    Proof Δ (.imp (holds xs s a) (possible xs q s a)) :=
  .impIntro (answer q s a (.logical (.premise .zero)))

end TimeTravelZF.Inaccessible.Induction.Answers
