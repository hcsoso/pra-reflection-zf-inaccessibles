import TimeTravelZF.LinkVaultSpecialSupportCheckSourceLog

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
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
def next (labels k : Term n) := pad (pad labels k) k

def stampAt (labels c ps : Term n) :=
  pad (snoc (pad labels .one) (label c ps)) (.numeral 2)

def nextKeep (k : Term n) (h : Proof Δ (Travel.slot labels i x)) :
    Proof Δ (Travel.slot (next labels k) i x) :=
  padKeep k (padKeep k h)

def stampKeep (c ps : Term n) (h : Proof Δ (Travel.slot labels i x)) :
    Proof Δ (Travel.slot (stampAt labels c ps) i x) :=
  padKeep _ (Birth.keep _ (padKeep _ h))

def stampHere (c ps : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (Travel.slot (stampAt labels c ps) (plus (clock s) .one) (label c ps)) := by
  have idx := (padSize labels .one).eqTrans (mapTwo .add sync (.refl _))
  exact padKeep _ ((mapTwo Lists.lookup (.refl _) idx.symmEq).eqTrans (Birth.last _ _))

def nextSize (N x k : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (.eq (size (next labels k)) (clock (output N s x k))) :=
  (padSize _ _).eqTrans ((mapTwo .add ((padSize _ _).eqTrans (mapTwo .add sync (.refl _)))
    (.refl _)).eqTrans (timeDraw _ _ _ _).symmEq)

def stampSize (N x c ps : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (.eq (size (stampAt labels c ps)) (clock (post N s x .zero))) := by
  have idx := (padSize labels .one).eqTrans (mapTwo .add sync (.refl _))
  have eq := (Birth.length (pad labels .one) (label c ps)).eqTrans
    ((mapOne .succ idx).eqTrans (addSucc _ _).symmEq)
  exact (padSize _ _).eqTrans ((mapTwo .add eq (.refl _)).eqTrans (timeDraw _ _ _ _).symmEq)

def insertionTape (labels c ps : Term n) :=
  next (next (stampAt labels c ps) (.numeral 2)) (.numeral 2)
def collectionTape (labels : Term n) := next (next labels (.numeral 4)) (.numeral 2)

def insertionLabel (c ps : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (Travel.slot (insertionTape labels c ps) (plus (clock s) .one) (label c ps)) :=
  nextKeep _ (nextKeep _ (stampHere c ps sync))
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
