import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalRows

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

namespace PhysicalRows

def Retains.draw (N s x k : Term n) : Retains s (output N s x k) :=
  fun h => Physical.draw _ _ _ h

def Retains.board (eq : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (snd t) (snd s))) :
    Retains s t := by
  intro Γ w f h
  refine Physical.liftEntry ?_ ?_ h
  · exact fun old => transferSame (mapOne .leftCode eq)
      (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode eq))) old
  · exact fun old => transferEdge (mapOne .leftCode eq)
      (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))) old

def Retains.same (s t u : Term n) : Retains (view s u) (view t u) :=
  Retains.board ((pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq)

def Retains.save (N s g t : Term n) : Retains s (view t (Exit.page N s g)) := by
  intro Γ w f h
  have toView : Retains (Birth.roof N (Exit.start N s g)) (view t (Exit.page N s g)) :=
    Retains.board (pairFields.right _ _)
  apply toView
  let x := Anchor.index s g
  let k : Term n := lengthTwo .zero
  refine Physical.liftEntry ?_ ?_ h
  · exact fun old => bornSame N .zero (runSame growLoop .zero (loopZero N (mid N s x k))
      (runSame growIns k (beginIns N s x k)
        (transferSame (prepareDots N s x k) (prepareSame N s x k) old)))
  · exact fun old => bornEdge N .zero (growLoop.edges .zero (loopZero N (mid N s x k))
      (growIns.edges k (beginIns N s x k)
        (transferEdge (prepareDots N s x k) (prepareDown N s x k) old)))

def Retains.thaw (s a d u v j z : Term n) : Retains (view s u) (result s a d u v j z) := by
  intro Γ w f h
  have eq : ∀ {Δ : List (Formula n)}, Proof Δ (.eq u (snd (view s u))) :=
    fun {_} => (pairFields.right _ _).symmEq
  have back : Retains (result s a d (snd (view s u)) v j z) (result s a d u v j z) :=
    Retains.board (mapOne .rightCode (mapTwo .pairCode (.refl _)
      (mapThree Trip.pasteBoard eq (.refl _) (.refl _))))
  exact back (Physical.restore _ _ _ _ _ _ h)

open Context (owner checks)
open Move (form proofAt canonical)
variable {dst : Term n}

def draw (a k : Term n) (old : Proof Δ (Context.checks N p s log y ctx xs cs))
    (h : Proof Δ (Physical.aligned s ctx xs cs)) :
    Proof Δ (Physical.aligned (output N s a k) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseOutput]
  exact Retains.draw _ _ _ _

def save (g : Term n) (old : Proof Δ (Context.checks N p s log y ctx xs cs))
    (h : Proof Δ (Physical.aligned s ctx xs cs)) :
    Proof Δ (Physical.aligned (view (Exit.dst N s g) (Exit.page N s g)) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseView,Cert.risePage]
  exact Retains.save _ _ _ _

def archive (t : Term n) (old : Proof Δ (Context.checks N p (view s u) log y ctx xs cs))
    (h : Proof Δ (Physical.aligned (view s u) ctx xs cs)) :
    Proof Δ (Physical.aligned (view t u) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseView,Cert.riseView]
  exact Retains.same _ _ _

def restore (a d v j z : Term n) (old : Proof Δ (Context.checks N p (view s u) log y ctx xs cs))
    (h : Proof Δ (Physical.aligned (view s u) ctx xs cs)) :
    Proof Δ (Physical.aligned (result s a d u v j z) ctx xs cs) := by
  refine rows ?_ old h
  unfold Raised
  rw [Cert.riseView,Cert.riseResult]
  exact Retains.thaw _ _ _ _ _ _ _

end PhysicalRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
