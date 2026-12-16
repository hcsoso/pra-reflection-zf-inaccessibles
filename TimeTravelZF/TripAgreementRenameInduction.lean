import TimeTravelZF.TripAgreementRenameLogic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
def establish (rule : Rule op k u v) (ih : Proof Δ (below op k u v (key f r g t z q))) :
    Proof Δ (claim op f r g t z q k u v) :=
  .impIntro (ready rule (PRA.under _ ih) (.logical (.premise .zero))).run

def next (rule : Rule op k u v) (ih : Proof Δ (below op k u v i)) :
    Proof Δ (below op k u v (.unary .succ i)) := by
  have idx := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst i))
    (Pass.restore (snd i))).eqTrans (PairRange.allPairs i)
  have one := establish (f := fst (fst i)) (r := snd (fst i))
    (g := fst (fst (snd i))) (t := snd (fst (snd i))) (z := fst (snd (snd i))) (q := snd (snd (snd i)))
    rule ((mapTwo (Inputs.check (test op)) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq op _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give one)
  exact (Inputs.yes ((mapTwo (test op) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (rule : Rule op (rise k) (rise u) (rise v)) (i : Term n) : Proof Δ (below op k u v i) := by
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
      exact .impIntro (next (op := op) (k := rise k) (u := rise u) (v := rise v) (i := .var 0) rule assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h



def launch (rule : Rule op (rise (pair g b)) (rise (world f s x y)) (rise (world f s x w)))
    (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f (.binary (Commute.targetRename op) g b) s x w) := by
  let out := Term.binary (Commute.targetRename op) g b
  have ok := premise (Commute.launch op g b).symmEq (Rename.initial f (pair s (pair x y)))
    (Rename.initial g b) (withinSelf out)
    ((start s f x y).level.eqTrans ((mapTwo .sub (pairFields.left g b) (.refl g)).eqTrans (diffSelf g)).symmEq) old
  exact earlier (all (op := op) (k := pair g b) (u := world f s x y) (v := world f s x w)
    rule (.unary .succ (key f f g g out out))) (withinSelf _) ok
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
