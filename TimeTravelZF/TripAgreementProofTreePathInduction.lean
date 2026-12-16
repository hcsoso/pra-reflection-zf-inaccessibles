import TimeTravelZF.TripAgreementProofTreePathGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

def below (test : Program 2) (H r i : Term n) :=
  Inputs.passes (guarded test) i (pair H r)

def Step (test : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (H r d p : Term m),
    Proof Γ (below test H r (addr H d p)) → Proof Γ (query test H r d p)

variable {test : Program 2} {H : Term n}
def advance (step : Step test) (ih : Proof Δ (below test H r i)) :
    Proof Δ (below test H r (.unary .succ i)) := by
  refine (Inputs.yes (admit ?_)).eqTrans ih
  let P := Formula.eq i (rebuild H i)
  have eq : Proof (P :: Δ) P := assumeEq
  exact .impIntro (step H r (fuel H i) (fst i)
    ((mapTwo (Inputs.check (guarded test)) eq.symmEq (.refl _)).eqTrans (PRA.under P ih)))

def all (step : Step test) (H r i : Term n) : Proof Δ (below test H r i) := by
  let A := below test (rise H) (rise r) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,below,Inputs.passes,bad,pair,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty _ _
    · simp only [A,below,Inputs.passes,bad,pair,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance step (H := rise H) (r := rise r) (i := .var 0) assumeEq)
  simpa only [A,below,Inputs.passes,bad,pair,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def childQuery (ih : Proof Δ (below test H r (addr H d p)))
    (ok : Proof Δ (allowed H d p c)) (lt : Proof Δ (Internal.lower c (.unary .succ b)))
    (bit : Proof Δ (Internal.lower .one i)) :
    Proof Δ (query test H r (.unary .pred d) (push i p)) :=
  obtainAt (Inputs.read ih (smaller ok lt bit))

def initial (step : Step test) (c r : Term n) :
    Proof Δ (query test c r c .zero) :=
  step c r c .zero (all step _ _ _)
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
