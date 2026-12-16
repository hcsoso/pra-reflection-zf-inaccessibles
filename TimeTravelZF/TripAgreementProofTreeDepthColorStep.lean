import TimeTravelZF.TripAgreementProofTreeDepthColorBoards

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
namespace Color
open Ledger (related)

namespace Boards

def trip (guards : Travel.Guards Δ N s x z y t j a b c d u v w) (h : Proof Δ (valid s)) :
    Proof Δ (valid (result s a d u v j z)) := by
  have here := Proof.conjLeft h
  have there := get (Proof.conjRight h) guards.past
  exact .conjIntro (.conjIntro
    (Picture.trip guards (.conjLeft here) (.conjLeft there) (.conjRight here) (.conjRight there))
    (Picture.paste _ _ _ _ _ (.conjRight here) (.conjRight there)))
    (pages (pairFields.left _ _) (.conjRight h))

def extend (N x : Term n) (h : Proof Δ (board (view s u))) :
    Proof Δ (board (view (born N s x) u)) := by
  refine rebase ((Archive.points _ _).eqTrans (Archive.points _ _).symmEq)
    ((Archive.graphEq _ _).eqTrans (Archive.graphEq _ _).symmEq) ?_ h
  intro P i a hit
  have e := (mapTwo Lists.lookup (pairFields.left _ _).symmEq (.refl i)).eqTrans hit
  exact (mapTwo Lists.lookup ((pairFields.left _ _).eqTrans (Birth.archive _ _ _)) (.refl i)).eqTrans
    (keep _ e)

def save (N x : Term n) (h : Proof Δ (valid s)) : Proof Δ (archive (born N s x)) := by
  refine collect ?_
  intro P u hit
  have src := changeMem (Birth.archive _ _ _).symmEq hit
  refine Picture.splitLast src (extend _ _ (get (PRA.under _ (PRA.under P (Proof.conjRight h)))
    (Reindex.search assumeEq))) (extend _ _ ?_)
  have e : Proof (.eq (snd s) u :: P :: Δ) (.eq (snd (view s u)) (snd s)) :=
    (pairFields.right _ _).eqTrans (Proof.symmEq assumeEq)
  exact same (mapOne .leftCode e) (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode e)))
    (pairFields.left _ _) (PRA.under _ (PRA.under P (Proof.conjLeft h)))

def birth (N x : Term n) (h : Proof Δ (valid s)) : Proof Δ (valid (born N s x)) :=
  .conjIntro (.conjIntro (Color.birth _ _ (.conjLeft (.conjLeft h)))
    (Picture.birth _ _ (.conjRight (.conjLeft h)))) (save _ _ h)

def transfer (ds : Proof Δ (.eq (dots t) (dots s))) (gs : Proof Δ (.eq (graph t) (graph s)))
    (ar : Proof Δ (.eq (fst t) (fst s))) (h : Proof Δ (valid s)) : Proof Δ (valid t) :=
  .conjIntro (same ds gs ar (.conjLeft h)) (pages ar (.conjRight h))

def move (e : Proof Δ (.eq t s)) (h : Proof Δ (valid s)) : Proof Δ (valid t) :=
  transfer (mapOne .leftCode (mapOne .rightCode e))
    (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e))))
    (mapOne .leftCode e) h

end Boards
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
