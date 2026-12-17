import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealSteps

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Steps

def reach (s a i k : Term n) :=
  Formula.imp (Floyd.boardClosed s) (.imp (valid s a k) (boundedEdge s (plus a i) (plus a k)))

def retarget (e : Proof Δ (.eq k j)) (h : Proof Δ (reach s a i k)) :
    Proof Δ (reach s a i j) := by
  let P := Floyd.boardClosed s
  let Q := valid s a j
  have ih := Proof.impElim (PRA.under P h) (branchAssumption P)
  have eq := PRA.under Q (PRA.under P e)
  have old := (mapTwo (Inputs.check test) eq (.refl (config s a))).eqTrans (branchAssumption Q)
  exact .impIntro (.impIntro (TriggerDraw.shiftEdge (.refl _) (mapTwo .add (.refl _) eq)
    (.impElim (PRA.under Q ih) old)))

def first (s a i : Term n) : Proof Δ (reach s a i (.unary .succ i)) :=
  .impIntro (.impIntro (read (branchAssumption _) (withinSelf _)))

def advance (h : Proof Δ (reach s a i k)) : Proof Δ (reach s a i (.unary .succ k)) := by
  let P := Floyd.boardClosed s
  let Q := valid s a (.unary .succ k)
  have cl := branchAssumption (Δ := Δ) P
  have v := branchAssumption (Δ := P :: Δ) Q
  have left := Proof.impElim (PRA.under Q (.impElim (PRA.under P h) cl))
    (shorten v (withinNext (withinSelf _)))
  exact .impIntro (.impIntro (Floyd.orderTrans (PRA.under Q cl) left (read v (withinSelf _))))

def claim (s a i d : Term n) := reach s a i (plus (.unary .succ i) d)

def distance (s a i d : Term n) : Proof Δ (claim s a i d) := by
  let A := claim (rise s) (rise a) (rise i) (.var 0)
  have law : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _))
      (.imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,claim,reach,Floyd.boardClosed,Floyd.closed,Floyd.valid,valid,config,boundedEdge,
        count,dots,size,Travel.graph,Birth.below,diagram,fst,snd,mem,pair,Internal.lower,plus,
        Inputs.passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
        Term.subst_one,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact retarget (addZero _).symmEq (first s a i)
    · simp only [A,claim,reach,Floyd.boardClosed,Floyd.closed,Floyd.valid,valid,config,boundedEdge,
        count,dots,size,Travel.graph,Birth.below,diagram,fst,snd,mem,pair,Internal.lower,plus,
        Inputs.passes,Inputs.bad,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,
        Term.subst_one,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (retarget (addSucc _ _).symmEq
        (advance (branchAssumption (claim (rise s) (rise a) (rise i) (.var 0)))))
  simpa only [A,claim,reach,Floyd.boardClosed,Floyd.closed,Floyd.valid,valid,config,boundedEdge,
        count,dots,size,Travel.graph,Birth.below,diagram,fst,snd,mem,pair,Internal.lower,plus,
        Inputs.passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
        Term.subst_one,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim d law

def earlier (cl : Proof Δ (Floyd.boardClosed s)) (h : Proof Δ (valid s a k))
    (lt : Proof Δ (Internal.lower k (.unary .succ i))) :
    Proof Δ (boundedEdge s (plus a i) (plus a k)) :=
  .impElim (.impElim (retarget lt (distance s a i _)) cl) h

end Seal.Steps
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
