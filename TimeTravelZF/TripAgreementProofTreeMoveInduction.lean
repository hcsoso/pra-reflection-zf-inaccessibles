import TimeTravelZF.TripAgreementProofTreeMoveStep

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
namespace Move
open Context (owner usable checks)
variable {dst nextLog ctx xs cs : Term n}

def Raised (N p s log dst nextLog : Term n) :=
  Change (rise N) (rise p) (rise s) (rise log) (rise dst) (rise nextLog)
variable (D : Raised N p s log dst nextLog)
include D

def all (i : Term n) : Proof Δ (below N p s log dst nextLog i) := by
  let e := params N p s log dst nextLog
  let A := Inputs.passes test (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise p) (rise s) (rise log) (rise dst) (rise nextLog) := by
        simp only [e,params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (Change.advance D (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (valid N p dst nextLog y f x c) :=
  earlier (all D (.unary .succ c)) (withinSelf _) old

def entry (old : Proof Δ (usable N p s log y f x c)) :
    Proof Δ (usable N p dst nextLog y f x c) :=
  .conjIntro (preserve D (.conjLeft old)) (.conjRight old)

def rows (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p dst nextLog y ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact Context.give (entry D (Context.take (Inputs.atRow (PRA.under _ old) assumeEq)))
end Move
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
