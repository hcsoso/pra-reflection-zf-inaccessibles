import TimeTravelZF.LinkVaultSpecialSupportEdge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
def funds (past : Term n) := fst (snd (snd past))

def pageAmount (e : Proof Δ (.eq u (finishAt N s t))) :
    Proof Δ (.eq (funds (pastAt N s t)) (Birth.amount u)) :=
  mapOne .leftCode ((controlsBirth N (roof N (born N s t)) .zero).symmEq.eqTrans
    (controlsMap e.symmEq))

def pageRoom (e : Proof Δ (.eq (output N s x l) (finishAt N a t)))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    Proof Δ (Internal.lower (funds (pastAt N a t)) (.numeral 2)) := by
  have next := (mapOne .leftCode (Birth.decrement N x l (Birth.notLast (withinPrev room)))).eqTrans
    (pairFields.left _ _)
  exact replaceBound ((pageAmount e).eqTrans next).symmEq (.refl _) (Birth.predLower room)

def insertionRoom (N x : Term n) (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    Proof Δ (Internal.lower (funds (insertionPage N s x)) (.numeral 2)) :=
  pageRoom (insertionEnd N s x) room

def collectionRoom (N x : Term n) (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    Proof Δ (Internal.lower (funds (collectionPage N s x)) (.numeral 2)) :=
  pageRoom (collectionEnd N s x) room

def early (a : Term n) (h : Proof Δ (Internal.lower v (inc i))) :
    Proof Δ (Internal.lower (plus v a) (inc i)) :=
  extendBound (fitOfGap (.refl (plus v a))) h

def beforeRoof (h : Proof Δ (Internal.lower v (inc i))) :
    Proof Δ (Internal.lower (previous v) (inc i)) :=
  replaceBound (back v).symmEq (.refl _) (early _ h)

def oldEdge (N x : Term n) (h : Proof Δ (Internal.lower (count s) (inc i))) :
    Proof Δ (mem (pageBelow (collectionPage N s x)) (pair i (previous (count s)))) :=
  collectionEdge N x (beforeRoof h)
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
