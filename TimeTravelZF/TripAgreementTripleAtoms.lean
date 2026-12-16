import TimeTravelZF.TripAgreementTripleFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Triple
variable {E : Formula n}

variable (H : Frame Δ f r g t h p u v a b w)
include H
def Frame.pairAtoms (lo : Proof Δ (Internal.lower (.numeral 2) (hd f))) :
    Proof Δ (.conj (atSlot w r (lhs f) (lhs h)) (atSlot w r (rhs f) (rhs h))) := by
  have other := replaceBound (.refl _) H.other lo
  have A := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (expose H.A))))) lo
  have B := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (expose H.B))))) other
  have C := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (expose H.C))))) lo
  have D := Proof.impElim (.conjLeft (.conjLeft (.conjRight (.conjRight (expose H.D))))) other
  exact .conjIntro (H.rule.apply H.evidence H.depth (.conjLeft A) (.conjLeft B) (.conjLeft C) (.conjLeft D))
    (H.rule.apply H.evidence H.depth (.conjRight A) (.conjRight B) (.conjRight C) (.conjRight D))

def Frame.oneAtom (lo : Proof Δ (Internal.lower (hd f) (.numeral 3)))
    (hi : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (atSlot w r (tl f) (tl h)) := by
  have lowH := replaceBound H.other (.refl _) lo
  have highH := replaceBound (.refl _) H.other hi
  have A := Proof.impElim (Proof.impElim (.conjLeft (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.A)))))) lo) hi
  have B := Proof.impElim (Proof.impElim (.conjLeft (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.B)))))) lowH) highH
  have C := Proof.impElim (Proof.impElim (.conjLeft (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.C)))))) lo) hi
  have D := Proof.impElim (Proof.impElim (.conjLeft (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.D)))))) lowH) highH
  exact H.rule.apply H.evidence H.depth A B C D

def Frame.rowAtom (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (atSlot w r (rhs f) (rhs h)) := by
  have other := H.other.symmEq.eqTrans tag
  have A := Proof.impElim (.conjRight (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.A)))))) tag
  have B := Proof.impElim (.conjRight (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.B)))))) other
  have C := Proof.impElim (.conjRight (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.C)))))) tag
  have D := Proof.impElim (.conjRight (.conjRight (.conjLeft (.conjRight (.conjRight (expose H.D)))))) other
  exact H.rule.apply H.evidence H.depth A B C D

def Frame.atoms : Proof Δ (ObjectWalk.atoms f h r w) :=
  .conjIntro (.impIntro ((H.weaken _).pairAtoms assumeEq))
    (.conjIntro (.impIntro (.impIntro (((H.weaken _).weaken _).oneAtom
      (.logical (.premise (.succ .zero))) assumeEq))) (.impIntro ((H.weaken _).rowAtom assumeEq)))
end Triple
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
