import TimeTravelZF.TripAgreementProofTreeReframeStep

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
namespace Reframe
open Context (owner equalEnv)
open Move (form proofAt)
def all (i : Term n) : Proof Δ (below N p s log w i) := by
  let e := params N p s log w
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise p) (rise s) (rise log) (rise w) := by
        simp only [e,params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (valid N p s log (frame w y) f x (run w c)) :=
  earlier (all (.unary .succ c)) (withinSelf _) old


def exactFrame (old : Proof Δ (Context.usable N p s log y f x c)) :
    Proof Δ (valid N p s log y f x (run y c)) :=
  relabel (recover (.conjRight old)) (.refl _) (.refl _) (preserve (.conjLeft old))
end Reframe
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
