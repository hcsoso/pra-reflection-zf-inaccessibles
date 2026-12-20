import TimeTravelZF.CertificateRootIndex

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Scan.MP Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open RootCode (arguments advance root)
variable {n : Nat} {Δ : List (Formula n)} {x y i w d a b t : Term n}

def shiftBody (d w i : Term n) :=
  Formula.eq (Action.vector .shift d (.binary arguments i w))
    (.binary arguments i (.unary .succ w))

def substBody (t d w i : Term n) :=
  Formula.eq (Action.vector (.inst t) d (.binary arguments i (.unary .succ w)))
    (.binary arguments i w)

def bump (h : Proof Δ (lower w (.binary .add (.unary .succ i) d)))
    (u : Proof Δ (shiftBody d w i)) : Proof Δ (shiftBody d w (.unary .succ i)) := by
  have head := (shift (gap h)).eqTrans
    (mapTwo .nodeCode (.refl .zero) (increase (enough h)).symmEq)
  exact (move .shift d (advance i w)).eqTrans
    ((Action.link .shift _ _ _).eqTrans
      ((mapTwo .nodeCode head u).eqTrans (advance i (.unary .succ w)).symmEq))

def lowerIndex (h : Proof Δ (lower w (.binary .add (.unary .succ i) d)))
    (u : Proof Δ (substBody t d w i)) : Proof Δ (substBody t d w (.unary .succ i)) := by
  have e := mapTwo .nodeCode (.refl .zero) (increase (enough h))
  have head := (mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step)
    e (.refl d) (.refl t))).eqTrans (subst t (gap h))
  exact (move (.inst t) d (advance i (.unary .succ w))).eqTrans
    ((Action.link (.inst t) _ _ _).eqTrans
      ((mapTwo .nodeCode head u).eqTrans (advance i w).symmEq))

def shiftVector (d w i : Term n) :
    Proof Δ (.imp (lower w (.binary .add i d)) (shiftBody d w i)) := by
  let A := Formula.imp (lower (rise w) (.binary .add (.var 0) (rise d)))
    (shiftBody (rise d) (rise w) (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,shiftBody,lower,Action.vector,Action.mode,Walk.right,Walk.value,
        Walk.ordinary,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (empty .shift d w (.unary .succ w))
    · simp only [A,shiftBody,lower,Action.vector,Action.mode,Walk.right,Walk.value,
        Walk.ordinary,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      exact bump (.logical (.premise .zero))
        (.impElim (.logical (.premise (.succ .zero))) (before (.logical (.premise .zero))))
  simpa only [A,shiftBody,lower,Action.vector,Action.mode,Walk.right,Walk.value,
        Walk.ordinary,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def substVector (t d w i : Term n) :
    Proof Δ (.imp (lower w (.binary .add i d)) (substBody t d w i)) := by
  let A := Formula.imp (lower (rise w) (.binary .add (.var 0) (rise d)))
    (substBody (rise t) (rise d) (rise w) (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,substBody,lower,Action.vector,Action.mode,Walk.right,Walk.value,
        Walk.parameter,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (empty (.inst t) d (.unary .succ w) w)
    · simp only [A,substBody,lower,Action.vector,Action.mode,Walk.right,Walk.value,
        Walk.parameter,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      exact lowerIndex (.logical (.premise .zero))
        (.impElim (.logical (.premise (.succ .zero))) (before (.logical (.premise .zero))))
  simpa only [A,substBody,lower,Action.vector,Action.mode,Walk.right,Walk.value,
        Walk.parameter,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def room (w : Term n) (d j : Nat) (h : j ≤ d) :
    Proof Δ (lower (Pattern.width w d) (.binary .add w (.numeral j))) := by
  match d, j with
  | 0, 0 => exact withinOf ((addZero _).eqTrans (addZero w))
  | d+1, 0 => exact withinNext (room w d 0 (Nat.zero_le d))
  | d+1, j+1 =>
    exact TreeScan.replaceBound (.refl _) (addSucc w (.numeral j)).symmEq
      (TreeScan.incBound (room w d j (Nat.le_of_succ_le_succ h)))

end TimeTravelZF.Arithmetic.Certificate.Template.Root
