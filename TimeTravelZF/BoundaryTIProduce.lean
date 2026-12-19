import TimeTravelZF.BoundaryTIWitness
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Witness
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
  {x y z a b : Term n} {A B : Signed.Formula}

theorem liftBody (xs : List (Term n)) (z : Term n) (A : Signed.Formula) :
    (supports xs z A).weaken = supports (xs.map rise) (rise z) A := by
  rw [Formula.weaken,← Formula.subst_var ((supports _ _ _).rename _),Formula.subst_rename,substSupports]
  have up (t : Term n) : t.subst (Term.var ∘ Fin.succ) = rise t := by
    rw [← Term.subst_rename,Term.subst_var]; rfl
  rw [up]
  exact congrArg (fun l => supports l (rise z) A) (List.map_congr_left (fun t _ => up t))

def join (l : Proof Δ (available xs A)) (r : Proof Δ (available xs B)) :
    Proof Δ (available xs (.conj A B)) := by
  let V := supports (xs.map rise) (.var 0) A
  let W := supports ((xs.map rise).map rise) (.var 0) B
  have d : Proof Δ (.imp (available xs B) (available xs (.conj A B))) := by
    refine .impIntro (.exElim (PRA.under _ l) ?_)
    have t : Proof (V :: (available xs B :: Δ).map Formula.weaken) (available xs B).weaken :=
      .logical (.premise (.succ .zero))
    rw [lifted] at t ⊢
    refine .exElim t ?_
    rw [lifted]
    have a : Proof (W :: (V :: (available xs B :: Δ).map Formula.weaken).map Formula.weaken)
        V.weaken := .logical (.premise (.succ .zero))
    unfold V at a
    rw [liftBody] at a
    exact pack (both a (.logical (.premise .zero)))
  exact .impElim d r

def bindAvailable (h : Proof Δ (available (x :: xs) A)) : Proof Δ (available xs (.ex A)) := by
  refine .exElim h ?_
  rw [lifted]
  exact pack (bind (x := rise x) (y := .var 0) (.logical (.premise .zero)))

def produce {n : Nat} {Δ : List (Formula n)} (xs : List (Term n)) (A : Signed.Formula)
    (yes : Proof Δ (NumberTerms.formula xs A)) : Proof Δ (available xs A) := by
  match A with
  | .atom d => exact pack (x := .zero) yes
  | .neg B => exact pack (x := .zero) yes
  | .conj B C => exact join (produce xs B (.conjLeft yes)) (produce xs C (.conjRight yes))
  | .ex B =>
    refine .exElim yes ?_
    rw [lifted]
    exact bindAvailable (x := .var 0) (produce (NumberTerms.under xs) B (.logical (.premise .zero)))
termination_by structural A

def sound {xs : List (Term n)} {z : Term n} (A : Signed.Formula) (d : Proof Δ (supports xs z A)) :
    Proof Δ (NumberTerms.formula xs A) := by
  match A with
  | .atom _ | .neg _ => exact d
  | .conj B C => exact .conjIntro (sound B (z := fst z) (.conjLeft d)) (sound C (z := snd z) (.conjRight d))
  | .ex B =>
    refine .exIntro (fst z) ?_
    rw [Answers.openChild]
    exact sound B (z := snd z) d
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.Witness
