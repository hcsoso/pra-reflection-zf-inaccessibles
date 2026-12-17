import TimeTravelZF.BoundaryFoldProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

variable (seed : Program 1) (advance : Program 3)

def dead (N t i : Term n) :=
  Formula.eq (state seed advance N (.binary rebuild i t)) .zero

def persist (absorb : Absorbs advance) (N t i d : Term n) :
    Proof Δ (.imp (dead seed advance N t i)
      (dead seed advance N t (.binary .add i d))) := by
  let A := Formula.imp (dead seed advance (rise N) (rise t) (rise i))
    (dead seed advance (rise N) (rise t) (.binary .add (rise i) (.var 0)))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,dead,state,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      exact (mapTwo (Machine.replay seed advance)
        (mapTwo rebuild (addZero _) (.refl _)) (.refl _)).eqTrans assumeEq
    · simp only [A,dead,state,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      exact (mapTwo (Machine.replay seed advance)
        ((mapTwo rebuild (addSucc (rise i) (.var 0)) (.refl (rise t))).eqTrans
          (rebuildNext _ _)) (.refl _)).eqTrans
        (deadNext seed advance absorb _ (.impElim (.logical (.premise (.succ .zero))) assumeEq))
  simpa only [A,dead,state,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim d all

/-- The premise that a tape is reconstructed at its own length is
carried by the compiler. No induction on arbitrary decoded histories is needed. -/
def prefixLive (absorb : Absorbs advance) (valid : Proof Δ (good t))
    (le : Proof Δ (lower (.unary Lists.size t) i)) (ok : Proof Δ (live seed advance N t)) :
    Proof Δ (live seed advance N (.binary rebuild i t)) := by
  let size := Term.unary Lists.size t
  have endEq := (mapTwo rebuild le (.refl t)).eqTrans valid
  have all := persist (Δ := Δ) seed advance absorb N t i (.binary .sub size i)
  have eq := mapTwo (Machine.replay seed advance) endEq (.refl N)
  exact .impIntro (.impElim (PRA.under _ ok)
    ((PRA.under _ eq.symmEq).eqTrans (.impElim (PRA.under _ all) assumeEq)))

def prefixAccepted (absorb : Absorbs advance) (valid : Proof Δ (good t))
    (le : Proof Δ (lower (.unary Lists.size t) i)) (ok : Proof Δ (live seed advance N t))
    (eq : Proof Δ (.eq h (.binary rebuild i t))) :
    Proof Δ (.eq (.binary (Machine.test seed advance) N h) .one) :=
  (mapTwo (Machine.test seed advance) (.refl N) eq).eqTrans
    (accept seed advance (prefixLive seed advance absorb valid le ok))

end TimeTravelZF.Inaccessible.Deduction
