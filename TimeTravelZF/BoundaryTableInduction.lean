import TimeTravelZF.BoundaryTableChange
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree.Parametric
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt)
open Annotation (consEq)
variable {log : Term n}


namespace Transport
open Context (owner)
open Move (form proofAt)
variable {dst nextLog : Term n}
variable {op nextOp : Program 2}
def Raised (op nextOp : Program 2) (N p s log q dst nextLog : Term n) :=
  Change op nextOp (rise N) (rise p) (rise s) (rise log) (rise q) (rise dst) (rise nextLog)
variable (D : Raised op nextOp N p s log q dst nextLog)
include D

def all (i : Term n) : Proof Δ (below op nextOp N p s log q dst nextLog i) := by
  let e := params N p s log q dst nextLog
  let A := Inputs.passes (test op nextOp) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op nextOp) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise p) (rise s) (rise log) (rise q) (rise dst) (rise nextLog) := by
        simp only [e,params,config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (Change.advance D (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def preserve (old : Proof Δ (valid op N p s log y f x c)) :
    Proof Δ (valid nextOp N q dst nextLog y f x c) :=
  earlier (all D (.unary .succ c)) (withinSelf _) old


end Transport
end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
