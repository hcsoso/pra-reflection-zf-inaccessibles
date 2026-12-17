import TimeTravelZF.BoundaryScheduleProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR
variable {g : Program 3}

def aligned (law : TapeLaw g) (N p i : Term n) : Proof Δ (synchronized g N p i) := by
  let A := synchronized g (rise N) (rise p) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simpa only [A,Formula.instantiate,dropRise,synchronized,good,lower,output,historyTerm,tapeAt,row,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero] using
        (atZero (Δ := Δ) law N p)
    · refine .impIntro ?_
      have h := atNext (Δ := A :: Δ.map Formula.weaken) law (rise N) (rise p) (.var 0)
        (.logical (.premise .zero))
      simpa only [A,atSuccessor,stepRise,synchronized,good,lower,output,historyTerm,tapeAt,row,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero] using h
  simpa only [A,Formula.instantiate,dropRise,synchronized,good,lower,output,historyTerm,tapeAt,row,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero] using Proof.allElim i all

def fromWhole (seed : Program 1) (advance : Program 3) (absorb : Absorbs advance)
    (law : TapeLaw g) (N p i : Term n)
    (ok : Proof Δ (live seed advance (.unary .succ N) (tapeAt g N p i))) :
    Proof Δ (.eq (.binary (Machine.test seed advance) (.unary .succ N) (output g N p i)) .one) := by
  have h := aligned (Δ := Δ) law N p i
  exact prefixAccepted seed advance absorb (.conjLeft h) (.conjLeft (.conjRight h)) ok
    (.conjRight (.conjRight h))

def translated (f : Program 3) (N p i : Term n)
    (ok : Proof Δ (live (Machine.init 0) (Machine.advance 0 (Machine.travelCode 0))
      (.unary .succ N) (tapeAt (stage f) N p i))) :
    Proof Δ ((game 0).accepts (translator f) N p i) :=
  fromWhole (Machine.init 0) _ (absorbChoose _ _ _)
    (iterationLaw seedCode [.roof 0,.roof 0] (Program.Replay.advance boardMoves.d boardMoves.t) f)
    N p i ok

end TimeTravelZF.Inaccessible.Deduction
