import TimeTravelZF.TripAgreementRestoreLogic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Restore
open Rename (act)
variable {op : Program 2}
def establish (ih : Proof Δ (below op k u v (key f r g t z q))) :
    Proof Δ (claim op f r g t z q k u v) :=
  .impIntro (ready (PRA.under _ ih) (.logical (.premise .zero))).run

def next (ih : Proof Δ (below op k u v i)) :
    Proof Δ (below op k u v (.unary .succ i)) := by
  have idx := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst i))
    (Pass.restore (snd i))).eqTrans (PairRange.allPairs i)
  have one := establish (f := fst (fst i)) (r := snd (fst i))
    (g := fst (fst (snd i))) (t := snd (fst (snd i))) (z := fst (snd (snd i))) (q := snd (snd (snd i)))
    ((mapTwo (Inputs.check (test op)) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq op _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give one)
  exact (Inputs.yes ((mapTwo (test op) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (i : Term n) : Proof Δ (below op k u v i) := by
  let e := env k u v
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = env (rise k) (rise u) (rise v) := by simp only [e,env,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (next (op := op) (k := rise k) (u := rise u) (v := rise v) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

/-- Recover the unrenamed right formula from its known image. This also
applies to a subformula reached with a nonzero initial binder depth. -/
def launch (room : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z))
    (slots : Proof Δ (SlotMap.reads op (fst k) (Rename.depth k t) (snd k) w y))
    (old : Proof Δ (ObjectWalk.compare f z s x y)) :
    Proof Δ (ObjectWalk.compare f g s x w) := by
  let u := world f s x y
  let dst := world f s x w
  let v := pair (Rename.depth k t) dst
  have A := start (Δ := Δ) s f x y
  have B := start (Δ := Δ) s f x w
  have D : Proof Δ (.eq (fst v) (Rename.depth k t)) := pairFields.left _ _
  have W : Proof Δ (.eq (snd v) dst) := pairFields.right _ _
  have head : Proof Δ (.eq (fst u) (fst (snd v))) :=
    (pairFields.left _ _).eqTrans ((mapOne .leftCode W).eqTrans (pairFields.left _ _)).symmEq
  have tail := mapOne .rightCode W
  have data := mapOne .rightCode tail
  have rel := SlotMap.change (B.right.symmEq.eqTrans (mapOne .rightCode data).symmEq)
    A.right.symmEq slots
  have link : Proof Δ (bindings op k u v) :=
    .conjIntro head (.conjIntro (A.state.eqTrans ((mapOne .leftCode tail).eqTrans B.state).symmEq)
      (.conjIntro (A.left.eqTrans ((mapOne .leftCode data).eqTrans B.left).symmEq)
        ((mapTwo (Inputs.check (SlotMap.test op)) (.refl _)
          (mapTwo .pairCode (mapTwo .pairCode D (.refl _)) (.refl _))).eqTrans rel)))
  have level := (mapTwo .add A.level D).eqTrans (zeroAdd _)
  have ok := premise eq (Rename.initial f (pair s (pair x y))) room (withinSelf z) level link old
  have result := earlier (all (op := op) (k := k) (u := u) (v := v)
    (.unary .succ (key f f g t z z))) (withinSelf _) ok
  have reduced : Proof Δ (ObjectWalk.check f f g t dst) :=
    (mapTwo (paramCourse ObjectWalk.step) (.refl _) W.symmEq).eqTrans result
  exact Pass.reset (Rename.initial _ _) room.fits B reduced

def joint (room : Rename.Room Δ g t k)
    (eq : Proof Δ (.eq (Rename.Target.entry op g t k) z))
    (slots : Proof Δ (SlotMap.aligned op (fst k) (Rename.depth k t) (snd k) w y))
    (old : Proof Δ (Joint.valid f z s x y)) :
    Proof Δ (Joint.valid f g s x w) :=
  .conjIntro (launch room eq (.conjLeft slots) (.conjLeft old))
    (launch room eq (.conjRight slots) (.conjRight old))

end Restore
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
