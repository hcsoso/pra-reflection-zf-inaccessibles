import TimeTravelZF.TripAgreementProofTreeDepthLedgerSubject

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

namespace Subject
def extend (E : Extends labels next) (h : Proof Δ (valid labels s i x k)) :
    Proof Δ (valid next s i x k) :=
  .conjIntro (Chain.extend E (.conjLeft h)) (.conjRight h)

def advance (N z l : Term n) (h : Proof Δ (valid labels s i x k)) :
    Proof Δ (valid labels (output N s z l) i x k) := by
  have pos := Proof.conjLeft (Proof.conjRight h)
  have right := draw N z l (Chain.topLive (.conjLeft h))
  exact .conjIntro (Chain.advance _ _ _ (.conjLeft h)) (.conjIntro (Birth.outputBase _ _ _ pos)
    (transitive (reverse (draw _ _ _ pos)) (transitive (.conjRight (.conjRight h)) right)))

def restore (b d v j z : Term n) (h : Proof Δ (valid labels (view s u) i x k)) :
    Proof Δ (valid labels (result s b d u v j z) i x k) := by
  have pos := Proof.conjLeft (Proof.conjRight h)
  have len := mapOne Lists.size (Archive.points (Δ := Δ) s u)
  have right := thaw b d v j z (Chain.topLive (.conjLeft h))
  exact .conjIntro (Chain.restore _ _ _ _ _ (.conjLeft h)) (.conjIntro
    (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _)
      (oldBound s (replaceBound len (.refl _) pos)))
    (transitive (reverse (thaw _ _ _ _ _ pos)) (transitive (.conjRight (.conjRight h)) right)))

def shiftTop (m : Term n) (h : Proof Δ (Chain.valid labels s x k)) :
    Proof Δ (.eq (hd (tl (.binary sendCode x m))) (plus m (hd (tl x)))) := by
  have path := Proof.conjLeft (Proof.conjRight h)
  have newPath := sendTrace m (.conjLeft h) path
  exact (headEqOf newPath).eqTrans ((headEq _ _).eqTrans ((addAssoc _ _ _).eqTrans
    (mapTwo .add (.refl m) ((headEqOf path).eqTrans (headEq _ _)).symmEq)))

def paste (b d u v j z : Term n) (h : Proof Δ (valid labels s i x k)) :
    Proof Δ (valid labels (result s b d u v j z) (plus (width u) i) (.binary sendCode x (width u)) k) := by
  have pos := Proof.conjLeft (Proof.conjRight h)
  have right := trip b d u v j z (Chain.topLive (.conjLeft h))
  have top := shiftTop (width u) (.conjLeft h)
  exact .conjIntro (Chain.paste _ _ _ _ _ _ (.conjLeft h)) (.conjIntro
    (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _) (Grid.offset _ pos))
    (transitive (reverse (trip _ _ _ _ _ _ pos)) (transitive (.conjRight (.conjRight h))
      (transitive right (reflex _ top.symmEq)))))
end Subject

def sendChain (m : Term n) (tag : Proof Δ (listTag x)) :
    Proof Δ (.eq (.binary sendCode (Row.chain x) m) (Row.chain (.binary sendCode x m))) := by
  have src := Cert.Vault.Dynamic.reveal (j := 0) tag
  have e := (mapTwo sendCode src (.refl m)).eqTrans (Multi.sendRow _ _)
  have t := (tailEqOf ((tailEqOf e).eqTrans (tailEq _ _))).eqTrans (tailShift _ _)
  exact (Multi.sendRow _ _).eqTrans (mapTwo .nodeCode (.refl _) t.symmEq)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
