import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedJointLogic

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.NumberFormula
open ObjectWalk Occurrence Inputs
set_option maxRecDepth 6500
set_option maxHeartbeats 800000
namespace Transport

def establish (ih : Proof Δ (below k u (index a p f r g t z q))) :
    Proof Δ (claim a p f r g t z q k u) :=
  .impIntro (ready (PRA.under _ ih) (.logical (.premise .zero))).run

def next (ih : Proof Δ (below k u i)) :
    Proof Δ (below k u (.unary .succ i)) := by
  have tail := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst (snd i)))
    (Pass.restore (snd (snd i)))).eqTrans (PairRange.allPairs (snd i))
  have idx := (mapTwo .pairCode (PairRange.allPairs (fst i)) tail).eqTrans (PairRange.allPairs i)
  have one := establish (a := fst (fst i)) (p := snd (fst i))
    (f := fst (fst (snd i))) (r := snd (fst (snd i)))
    (g := fst (fst (snd (snd i)))) (t := snd (fst (snd (snd i))))
    (z := fst (snd (snd (snd i)))) (q := snd (snd (snd (snd i))))
    ((mapTwo (Inputs.check test) idx (.refl _)).eqTrans ih)
  rw [← inst] at one
  have ok := (testEq _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (i : Term n) : Proof Δ (below k u i) := by
  let e := pair k u
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = pair (rise k) (rise u) := by simp only [e,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (next (k := rise k) (u := rise u) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def launch (d : Term n) (old : Proof Δ (ObjectWalk.compare f g s x y)) :
    Proof Δ (ObjectWalk.compare f (D g d) s x y) := by
  let k := Fusion.Form.frame f d .zero
  let u := world f s x y
  let z := D g d
  let i := index f f f f g g z z
  have ok := premise (k := k) (p := f) (u := u) (f := f) (r := f) (g := g) (t := g) (z := z) (q := z)
    (mapTwo _ (.refl g) (Fusion.Form.depth f d .zero)) (Fusion.Form.room f d .zero)
    (withinSelf _) (withinSelf _) (withinSelf _) old
  exact (establish (all i)).impElim ok

end Transport

/-- Shifting numerical variables preserves both object comparisons, including the scope probe. -/
def moveJoint (d : Term n) (old : Proof Δ (ObjectWalk.Joint.valid f g s x y)) :
    Proof Δ (ObjectWalk.Joint.valid f (D g d) s x y) :=
  .conjIntro (Transport.launch d old.conjLeft) (Transport.launch d old.conjRight)

end ProofTree.Path.Retain.Related.NumberFormula
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
