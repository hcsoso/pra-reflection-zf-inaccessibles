import TimeTravelZF.TripAgreementProofTreeMoveInduction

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

open Track.Batch (Directed sameView thaw savePage keepCaller)

def draw (a b : Term n) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p (output N s a (.unary .succ b)) log y ctx xs cs) := by
  refine rows ?_ old
  unfold Raised
  rw [Cert.riseOutput]
  have e : rise (.unary .succ b) = Term.unary .succ (rise b) := by simp only [rise,Term.rename_unary]
  rw [e]
  exact ⟨fun h => ObjectWalk.Joint.drawEdge _ _ _ h,fun h => Track.drawCaller _ _ h⟩

def append (a : Term n) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p s (snoc log a) y ctx xs cs) := by
  refine rows ?_ old
  unfold Raised
  have e : rise (snoc log a) = snoc (rise log) (rise a) := by
    simp only [snoc,push,rise,Term.rename_binary,Term.rename_zero]
  rw [e]
  exact ⟨fun h => h,fun h => Track.extendCaller _ h⟩

def keep (live : Archive.Link (rise N) (rise s) (rise dst))
    (D : Directed (rise s) (rise dst)) (E : Directed (rise (rise s)) (rise (rise dst)))
    (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p dst log y ctx xs cs) :=
  rows ⟨fun h => D.symmetric.edge h,fun h => keepCaller live D E h⟩ old

def save (g : Term n) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p (view (Exit.dst N s g) (Exit.page N s g)) log y ctx xs cs) := by
  refine keep (Cert.captureLink _ _ _) ?_ ?_ old
  all_goals simp only [Cert.riseView,Cert.risePage]; exact savePage _ _ _ _

def drawSaved (x k : Term n) (old : Proof Δ (checks N p (view s u) log y ctx xs cs)) :
    Proof Δ (checks N p (view (output N s x k) u) log y ctx xs cs) := by
  refine keep (Cert.drawLink _ _ _ _ _) ?_ ?_ old
  all_goals simp only [Cert.riseView]; exact sameView _ _ _

def tripSaved (a d b v j z : Term n) (old : Proof Δ (checks N p (view s u) log y ctx xs cs)) :
    Proof Δ (checks N p (view (result s a d b v j z) u) log y ctx xs cs) := by
  refine keep (Cert.tripLink _ _ _ _ _ _ _ _ _) ?_ ?_ old
  all_goals simp only [Cert.riseView]; exact sameView _ _ _

def restore (a d v j z : Term n) (old : Proof Δ (checks N p (view s u) log y ctx xs cs)) :
    Proof Δ (checks N p (result s a d u v j z) log y ctx xs cs) := by
  refine keep (Cert.resumeLink _ _ _ _ _ _ _ _) ?_ ?_ old
  all_goals simp only [Cert.riseView,Cert.riseResult]; exact thaw _ _ _ _ _ _ _
end Move
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
