import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationJointLogic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open ObjectWalk Occurrence Inputs
set_option maxRecDepth 6500
set_option maxHeartbeats 800000
namespace Transport
variable (op : Program 3)

def establish (ih : Proof Δ ((below op) k u (index a p f r g t z q))) :
    Proof Δ ((claim op) a p f r g t z q k u) :=
  .impIntro (ready op (PRA.under _ ih) (.logical (.premise .zero))).run

def next (ih : Proof Δ ((below op) k u i)) :
    Proof Δ ((below op) k u (.unary .succ i)) := by
  have tail := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst (snd i)))
    (Pass.restore (snd (snd i)))).eqTrans (PairRange.allPairs (snd i))
  have idx := (mapTwo .pairCode (PairRange.allPairs (fst i)) tail).eqTrans (PairRange.allPairs i)
  have one := establish op (a := fst (fst i)) (p := snd (fst i))
    (f := fst (fst (snd i))) (r := snd (fst (snd i)))
    (g := fst (fst (snd (snd i)))) (t := snd (fst (snd (snd i))))
    (z := fst (snd (snd (snd i)))) (q := snd (snd (snd (snd i))))
    ((mapTwo (Inputs.check (test op)) idx (.refl _)).eqTrans ih)
  rw [← (inst op)] at one
  have ok := ((testEq op) _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give one)
  exact (Inputs.yes ((mapTwo (test op) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (i : Term n) : Proof Δ ((below op) k u i) := by
  let e := pair k u
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = pair (rise k) (rise u) := by simp only [e,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (next op (k := rise k) (u := rise u) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h



def launch (d t : Term n) (old : Proof Δ (ObjectWalk.compare f (D op t z d) s x y)) :
    Proof Δ (ObjectWalk.compare f z s x y) := by
  let k := Fusion.Form.frame f d t
  let u := world f s x y
  let g := D op t z d
  let i := index f f f f g g z z
  have ok := premise op (k := k) (p := f) (u := u) (f := f) (r := f) (g := g) (t := g) (z := z) (q := z)
    (mapThree _ (.refl z) (Fusion.Form.depth f d t) (pairFields.right _ _)) (Fusion.Form.room f d t)
    (withinSelf _) (withinSelf _) (withinSelf _) old
  exact (establish op (all op i)).impElim ok
end Transport

/-- Raw numerical instantiation leaves the object comparisons unchanged. -/
def moveJoint (op : Program 3) (d t : Term n) (old : Proof Δ (ObjectWalk.Joint.valid f (D op t z d) s x y)) :
    Proof Δ (ObjectWalk.Joint.valid f z s x y) :=
  .conjIntro (Transport.launch op d t old.conjLeft) (Transport.launch op d t old.conjRight)


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
