import TimeTravelZF.TripAgreementPassCases

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Pass
variable {opening : Bool}
def establish (ih : Proof Δ (below opening u v a b (keyAt f r g t h p z q))) :
    Proof Δ (claim opening f r g t h p z q u v a b) := by
  let P := Formula.eq f h
  let Q := Formula.eq g z
  let W := premise opening f r g t p q u v a b
  have eq : Proof (Q :: P :: Δ) (.eq (keyAt f r g t f p g q) (keyAt f r g t h p z q)) :=
    mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .pairCode (PRA.under Q assumeEq) (.refl _)) (mapTwo .pairCode assumeEq (.refl _)))
  have prev := (mapTwo (Inputs.check (test opening)) eq (.refl _)).eqTrans
    (PRA.under Q (PRA.under P ih))
  exact .impIntro (.impIntro (.impIntro (ready (PRA.under W prev) (.logical (.premise .zero))).run))

def restore (i : Term n) :
    Proof Δ (.eq (addr (fst (fst i)) (snd (fst i)) (fst (snd i)) (snd (snd i))) i) :=
  (mapTwo .pairCode (PairRange.allPairs _) (PairRange.allPairs _)).eqTrans (PairRange.allPairs i)

def next (ih : Proof Δ (below opening u v a b i)) :
    Proof Δ (below opening u v a b (.unary .succ i)) := by
  have idx := (mapTwo .pairCode (restore (Δ := Δ) (fst i)) (restore (snd i))).eqTrans (PairRange.allPairs i)
  have one := establish (f := fst (fst (fst i))) (r := snd (fst (fst i)))
    (g := fst (snd (fst i))) (t := snd (snd (fst i))) (h := fst (fst (snd i)))
    (p := snd (fst (snd i))) (z := fst (snd (snd i))) (q := snd (snd (snd i)))
    ((mapTwo (Inputs.check (test opening)) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq opening _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free opening)).give one)
  exact (Inputs.yes ((mapTwo (test opening) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (opening : Bool) (u v a b i : Term n) : Proof Δ (below opening u v a b i) := by
  let e := env u v a b
  let A := Inputs.passes (test opening) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test opening) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have eq : rise e = env (rise u) (rise v) (rise a) (rise b) := by
        simp only [e,env,pair,rise,Term.rename_binary]
      rw [eq]
      exact .impIntro (next (opening := opening) (u := rise u) (v := rise v)
        (a := rise a) (b := rise b) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def transfer (L : Rename.Room Δ f r u) (R : Proof Δ (Internal.lower t g))
    (M : Rename.Room Δ f p v) (N : Proof Δ (Internal.lower q g))
    (path : Path Δ opening u r v p a b) (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (ObjectWalk.check f p g q v) :=
  earlier (all opening u v a b (.unary .succ (keyAt f r g t f p g q)))
    (withinSelf _) (conditions L R M N path old)
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
