import TimeTravelZF.TripAgreementProofTreeDepthLedgerRead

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

def draw (N x k : Term n) (lt : Proof Δ (validAt (count s) i)) :
    Proof Δ (related s i (output N s x k) i) :=
  coordinates (Inputs.available lt) (Birth.outputSlot N x k (Inputs.available lt)) (.refl _) (.refl _)

def trip (a d u v j z : Term n) (lt : Proof Δ (validAt (count s) i)) :
    Proof Δ (related s i (result s a d u v j z) (plus (width u) i)) :=
  copied (Inputs.available lt) (Travel.oldSlot _ _ _ _ _ _ (Inputs.available lt))

def thaw (a d v j z : Term n) (lt : Proof Δ (validAt (count (view s u)) i)) :
    Proof Δ (related (view s u) i (result s a d u v j z) i) := by
  have old := Inputs.available lt
  have e := (mapTwo Lists.lookup (Archive.points (Δ := Δ) s u).symmEq (.refl i)).eqTrans old
  exact coordinates old (Denials.prefixSlot s a d v j z e) (.refl _) (.refl _)

def transitive (a : Proof Δ (related s i t j)) (b : Proof Δ (related t j u k)) :
    Proof Δ (related s i u k) :=
  .conjIntro ((Proof.conjLeft a).eqTrans (.conjLeft b)) ((Proof.conjRight a).eqTrans (.conjRight b))

def reverse (h : Proof Δ (related s i t j)) : Proof Δ (related t j s i) :=
  .conjIntro (Proof.conjLeft h).symmEq (Proof.conjRight h).symmEq

def carry (a d u v j z : Term n) (lt : Proof Δ (validAt (count s) i))
    (h : Proof Δ (member labels s i x)) :
    Proof Δ (member labels (result s a d u v j z) (plus (width u) i)
      (.binary sendCode x (width u))) :=
  copyMember _ (trip _ _ _ _ _ _ lt) h

open Support.Check.Origin
def Extends (labels next : Term n) :=
  ∀ {Γ : List (Formula n)} {i x : Term n}, Proof Γ (Travel.slot labels i x) →
    Proof Γ (Travel.slot next i x)

def extendTag (E : Extends labels next) (h : Proof Δ (tagged labels s i mark)) :
    Proof Δ (tagged next s i mark) :=
  .conjIntro (.conjLeft h) (E (.conjRight h))

def extendMember (E : Extends labels next) (lt : Proof Δ (inRange labels (timeAt s i)))
    (h : Proof Δ (member labels s i x)) : Proof Δ (member next s i x) :=
  change (.refl _) (Inputs.value (E (Inputs.available lt))).symmEq h

def further (a : Extends labels next) (b : Extends next g) : Extends labels g :=
  fun h => b (a h)

def blankDraw (labels k : Term n) : Extends labels (Support.Check.Origin.next labels k) :=
  fun h => nextKeep k h

def stampedDraw (labels c ps : Term n) : Extends labels (stampAt labels c ps) :=
  fun h => stampKeep c ps h

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
