import TimeTravelZF.TripAgreementFusionDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Fusion
open Library Library.Partial Lowering
open Inputs
open Inputs.Archive.Links.Cert.Vault.Dynamic (Across two)
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Form
open Inputs.Archive.Links.Cert.Vault
variable {mode : Bool}

def checkAt (ih : Proof Δ (below u x (pair f r))) : Proof Δ (rule f r u x) := by
  let P := guard f r u
  have ok : Proof (P :: Δ) P := .logical (.premise .zero)
  exact .impIntro (establish ⟨PRA.under P ih,⟨.conjLeft ok,.conjRight ok⟩⟩)

def advance (ih : Proof Δ (below u x i)) : Proof Δ (below u x (.unary .succ i)) := by
  have idx := PairRange.allPairs (Δ := Δ) i
  have h := checkAt (f := fst i) (r := snd i)
    ((mapTwo (Inputs.check test) idx (.refl _)).eqTrans ih)
  rw [← inst] at h
  have e := (testEq _ _ _ _).eqTrans ((Test.correct _ plain).give h)
  exact (Inputs.yes ((mapTwo test idx.symmEq (.refl _)).eqTrans e)).eqTrans ih

def all (u x i : Term n) : Proof Δ (below u x i) := by
  let e := pair u x
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = pair (rise u) (rise x) := by simp only [e,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (u := rise u) (x := rise x) (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

/-- The remaining allowance decreases at binders. The code of the
intermediate closed formula needs no bound in this induction. -/
def formula (f d w x : Term n) : Proof Δ (goal f d w x) := by
  have h := earlier (all (Δ := Δ) (frame f d w) x (.unary .succ (pair f f)))
    (withinSelf _) (room f d w)
  have p : Proof Δ (.eq (snd (frame f d w)) w) := pairFields.right _ _
  exact (congr false (congr true (.refl _) (.refl _) p.symmEq) (.refl _) (.refl _)).eqTrans
    ((changeDepth (depth _ _ _) h).eqTrans
      (congr true (.refl _) (.refl _) (mapTwo .nodeCode (.refl _) p)))

def strip (f w : Term n) :
    Proof Δ (.eq (Walk.code w (tagTerm 11 f)) (tagTerm 11 (run true f .one (Env.nums w)))) :=
  (start true _ _).eqTrans (binder true _ _ _ (withinSelf _))

def openAt (f w x : Term n) :
    Proof Δ (.eq (run false (run true f .one (Env.nums w)) .zero x)
      (Walk.code (Env.extended true w x) f)) :=
  (formula f .zero (Env.nums w) x).eqTrans
    ((congr true (.refl _) (.refl _) (Proof.conjRight (Env.extendEq true w x)).symmEq).eqTrans
      (start true _ _).symmEq)

/-- Specialize agreement under a number binder at a common witness.
Neither body is assumed to be a quote of a fixed Lean formula. -/
def openBoth (x : Term n) (e : Proof Δ (Correspondence.agreement w v (tagTerm 11 f) (tagTerm 11 g))) :
    Proof Δ (Correspondence.agreement (Env.extended true w x) (Env.extended true v x) f g) := by
  have eq := Walk.strip 11 ((strip f w).symmEq.eqTrans (e.eqTrans (strip g v)))
  exact (openAt f w x).symmEq.eqTrans
    ((congr false eq (.refl _) (.refl _)).eqTrans (openAt g v x))
end Form
end Fusion

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
