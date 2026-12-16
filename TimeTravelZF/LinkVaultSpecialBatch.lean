import TimeTravelZF.LinkVaultSpecialTrigger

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
open Birth
/-- The two saved denials have different mark positions, but the same
new representative and the same trigger key. -/
def insertion (N s x y w h c : Term n) :
    let u := output N s x (.numeral 2)
    let v := output N u y (.numeral 2)
    let m := count s
    let j := count (originAt N u y)
    let k := count (originAt N v y)
    Proof Δ (.eq (.ternary TriggerRecord.insertion w (pair m h) c)
      (pair (Travel.denial j (.unary .succ j) (frameAt w m h c 3 1) .zero)
        (Travel.denial k (.unary .succ k) (frameAt w m h c 4 1) .zero))) := by
  let u := output N s x (.numeral 2)
  have first := advanceWidth (Δ := Δ) N s x 2
  have second := (advanceWidth N u y 2).eqTrans ((mapTwo .add first (.refl _)).eqTrans
    ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum 4 4))))
  exact (insertionEq _ _ _ _).eqTrans (mapTwo .pairCode
    (atBirth N y w h c 3 1 4 first) (atBirth N y w h c 4 1 8 second))

def collection (N s x w h c : Term n) :
    let u := output N s x (.numeral 4)
    let m := count s
    let j := count (originAt N u x)
    Proof Δ (.eq (.ternary TriggerRecord.collection w (pair m h) c)
      (Travel.denial j (.unary .succ j) (frameAt w m h c 5 5) .zero)) :=
  (collectionEq _ _ _ _).eqTrans (atBirth N x w h c 5 5 8 (advanceWidth N s x 4))

def reserveAt (N s x f : Term n) :=
  let q := originAt N s x
  let m := count q
  Denials.live N (post N s x .zero) m (.unary .succ m) m (fresh N q) (mark N q)
    (snd (roof N q)) (fresh N q) f

def collectionReserve (s x : Term n) (grade : Proof Δ (Internal.lower N (Funding.required f))) :
    Proof Δ (reserveAt N (output N s x (.numeral 4)) x f) :=
  issue _ _ grade

def insertionReserve (s x y : Term n)
    (L : Proof Δ (Internal.lower N (Funding.required f)))
    (B : Proof Δ (Internal.lower N (Funding.required h))) :
    let u := output N s x (.numeral 2)
    let v := output N u y (.numeral 2)
    let q := originAt N u y
    let j := count q
    Proof Δ (.conj (Denials.live N (post N v y .zero) j (.unary .succ j) j
      (fresh N q) (mark N q) (snd (roof N q)) (fresh N q) f)
      (reserveAt N v y h)) :=
  .conjIntro (Special.preserve y .one (issue _ _ L)) (issue _ _ B)
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
