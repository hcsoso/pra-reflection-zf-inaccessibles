import TimeTravelZF.TripAgreementTrackThree

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

/-- The live endpoint of the receiver and the live endpoint of the
argument have a common comparison point. Build the two directions
directly in the new graph without assuming transitivity in the old one. -/
def splice (d j z : Term n) (receiver : Proof Δ (linked s u a v i x y))
    (arg : Proof Δ (agrees s w y)) :
    Proof Δ (agrees (result s a d u v j z) x (plus (width u) w)) := by
  have A := Proof.conjRight receiver
  have B := Proof.conjRight A
  have C := Proof.conjRight B
  have D := Proof.conjRight C
  have L := oldBound s (u := u) (Proof.conjLeft B)
  have M := offset (width u) (Proof.conjLeft C)
  have Y := offset (width u) (Proof.conjLeft D)
  have W := offset (width u) (Proof.conjLeft arg)
  have first := freshEdge s d j (Proof.conjLeft receiver) (Proof.conjLeft A) u
  have second := liveEdge a d u v j (Proof.conjRight D)
  have third := liveEdge a d u v j (Proof.conjLeft (Proof.conjRight (Proof.conjRight arg)))
  have e := (countTrip (Δ := Δ) s a d u v j z).symmEq
  exact .conjIntro (replaceBound e (.refl _) L) (.conjIntro (replaceBound e (.refl _) W)
    (.conjIntro
      (changeMem (pasteEq _ _ _ _ _ _ _) (satThree _ L M Y W (direct first) (direct second) (reverse third)))
      (changeMem (pasteEq _ _ _ _ _ _ _) (satThree _ W Y M L (direct third) (reverse second) (reverse first)))))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
