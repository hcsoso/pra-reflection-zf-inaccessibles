import TimeTravelZF.RootSearch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def searchInterval (x b r d : Term n)
    (pad : Proof Δ (.eq (.binary .add b r) (.binary .add x x))) :
    Proof Δ (.eq (.binary searchP (.binary .add x d) (.binary .add (sq x) b)) x) := by
  let ok := Formula.eq (.binary .add b r) (.binary .add x x)
  let a := Term.binary searchP (.binary .add (rise x) (.var 0))
    (.binary .add (sq (rise x)) (rise b))
  have h : Proof (ok :: Δ) ((Formula.eq a (rise x)).instantiate d) := by
    refine eqInd a (rise x) d ?_ ?_
    · simp only [a, sq, Formula.instantiate, Formula.subst, Term.subst_binary, dropRise,
        Term.subst, Fin.cases_zero]
      exact (mapTwo searchP (addZero x) (.refl _)).eqTrans (searchStart _ _)
    · let Γ := Formula.eq a (rise x) :: (ok :: Δ).map Formula.weaken
      have hn : Proof Γ ok.weaken := .logical (.premise (.succ .zero))
      have hp : Proof Γ (.eq (.binary .add (rise b) (rise r)) (.binary .add (rise x) (rise x))) := by
        simpa only [ok, Formula.weaken, Formula.rename, Term.rename_binary, rise] using hn
      simp only [a, sq, atSuccessor, Formula.subst, Term.subst_binary, stepRise,
        Term.subst, Fin.cases_zero]
      exact (mapTwo searchP (addSucc _ _) (.refl _)).eqTrans
        ((searchStay _ _ _ (.var 0) hp).eqTrans assumeEq)
  have t := Proof.impElim (.impIntro h) pad
  simpa only [a, sq, Formula.instantiate, Formula.subst, Term.subst_binary, dropRise,
    Term.subst, Fin.cases_zero] using t

def rootOpen (x : Term n) :
    Proof Δ (.eq (.unary .rootCode x) (.binary searchP x x)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact binaryComp searchP (.proj 0) (.proj 0) xs (.equation (.proj 0 xs)) (.equation (.proj 0 xs))

def rootInterval (x b r : Term n)
    (pad : Proof Δ (.eq (.binary .add b r) (.binary .add x x))) :
    Proof Δ (.eq (.unary .rootCode (.binary .add (sq x) b)) x) := by
  let v := Term.binary .mul x (.unary .pred x)
  have size := ((addComm (Δ := Δ) x v).eqTrans (sqExtra x)).symmEq
  have limit := (mapTwo .add size (.refl b)).eqTrans (addAssoc x v b)
  exact (rootOpen _).eqTrans ((mapTwo searchP limit (.refl _)).eqTrans
    (searchInterval _ _ _ _ pad))

def offsetP : Program 1 := sub.apply₂ (.proj 0) (mul.apply₂ rootCode rootCode)

def decodeOffset {p x b : Term n} (eq : Proof Δ (.eq p (.binary .add (sq x) b)))
    (root : Proof Δ (.eq (.unary .rootCode p) x)) :
    Proof Δ (.eq (.unary offsetP p) b) := by
  let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
  have hp : Proof Δ (.eq (.app (.proj 0) xs) (.binary .add b (sq x))) :=
    Proof.eqTrans (.equation (.proj 0 xs)) (eq.eqTrans (addComm _ _))
  exact (binaryComp .sub (.proj 0) _ xs hp
    (binaryComp .mul rootCode rootCode xs root root)).eqTrans (cancelAdd _ _)

end TimeTravelZF.Aux.Replay.Numeric.Internal
