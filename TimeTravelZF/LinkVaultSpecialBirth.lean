import TimeTravelZF.LinkVaultSpecialSteps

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
def originAt (N s x : Term n) := prior N s x .zero

def widthAt (N s x : Term n) :
    Proof Δ (.eq (count (originAt N s x)) (plus (count s) (.numeral 2))) :=
  (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode
    (loopZero N (mid N s x (.numeral 2)))))).eqTrans
    ((growIns.widthEq (.numeral 2) (beginIns N s x (.numeral 2))).eqTrans
      (mapTwo .add (mapOne Lists.size (prepareDots N s x (.numeral 2))) (.refl _)))

def issue (s x : Term n) (grade : Proof Δ (Internal.lower N (Funding.required f))) :
    let q := originAt N s x
    let m := count q
    Proof Δ (Denials.live N (post N s x .zero) m (.unary .succ m) m (fresh N q) (mark N q)
      (snd (roof N q)) (fresh N q) f) := by
  have res := drawReserve (Δ := Δ) N s x .zero
  have ref := (drawReturn s x .zero (extendBound grade (Denials.positive f))).identified
  exact .conjIntro (Denials.pack ⟨res.live,res.page,res.origin,res.full,extendBound res.creditBound grade⟩) ref

def preserve (x k : Term n) (old : Proof Δ (Denials.live N s y t j a d u v f)) :
    Proof Δ (Denials.live N (output N s x (.unary .succ k)) y t j a d u v f) := by
  have res := Denials.unpack (Proof.conjLeft old)
  exact .conjIntro (Denials.pack (Birth.preserve x _ res)) (Birth.later x k res (Denials.positive f)).identified

def physical (N s x frame : Term n) :
    let m := count (originAt N s x)
    Proof Δ (.eq (.binary TriggerRecord.saveDenial (count s) frame)
      (Travel.denial m (.unary .succ m) frame .zero)) := by
  have e := (widthAt (Δ := Δ) N s x).symmEq
  let y := plus (count s) (.numeral 2)
  have top := (addSucc (Δ := Δ) y .zero).eqTrans (mapOne .succ ((addZero y).eqTrans e))
  exact (denialEq _ _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode e (mapTwo .pairCode top (.refl _))))
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
