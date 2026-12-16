import TimeTravelZF.TripAgreementPassTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Pass
variable {opening : Bool}
structure Frame (Δ : List (Formula n)) (opening : Bool) (f r g t p q u v a b : Term n) where
  ih : Proof Δ (below opening u v a b (keyAt f r g t f p g q))
  oldL : Rename.Room Δ f r u
  oldR : Proof Δ (Internal.lower t g)
  newL : Rename.Room Δ f p v
  newR : Proof Δ (Internal.lower q g)
  path : Path Δ opening u r v p a b
  ok : Proof Δ (ObjectWalk.check f r g t u)

def ready (ih : Proof Δ (below opening u v a b (keyAt f r g t f p g q)))
    (h : Proof Δ (premise opening f r g t p q u v a b)) :
    Frame Δ opening f r g t p q u v a b := by
  have A := Proof.conjRight (Proof.conjRight h)
  have B := Proof.conjRight A
  have C := Proof.conjRight (Proof.conjRight B)
  have D := Proof.conjRight C
  have E := Proof.conjRight D
  exact ⟨ih,⟨.conjLeft h,.conjLeft (.conjRight h)⟩,.conjLeft A,
    ⟨.conjLeft B,.conjLeft (.conjRight B)⟩,.conjLeft C,⟨.conjLeft D,.conjLeft E⟩,.conjRight E⟩

def conditions (L : Rename.Room Δ f r u) (R : Proof Δ (Internal.lower t g))
    (M : Rename.Room Δ f p v) (N : Proof Δ (Internal.lower q g))
    (path : Path Δ opening u r v p a b) (ok : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (premise opening f r g t p q u v a b) :=
  .conjIntro L.fits (.conjIntro L.cap (.conjIntro R (.conjIntro M.fits
    (.conjIntro M.cap (.conjIntro N (.conjIntro path.data (.conjIntro path.depth ok)))))))

variable (H : Frame Δ opening f r g t p q u v a b)
include H

def Frame.weaken (P : Formula n) : Frame (P :: Δ) opening f r g t p q u v a b :=
  ⟨PRA.under P H.ih,⟨PRA.under P H.oldL.fits,PRA.under P H.oldL.cap⟩,PRA.under P H.oldR,
    ⟨PRA.under P H.newL.fits,PRA.under P H.newL.cap⟩,PRA.under P H.newR,
    H.path.weaken P,PRA.under P H.ok⟩

def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (m : Proof Δ (Internal.lower g (.unary .succ j)))
    (read : Proof Δ (access f r g t u i r j t)) :
    Proof Δ (access f p g q v i p j q) := by
  have old := simple H.oldL.fits H.oldR l m
  have new := simple H.newL.fits H.newR l m
  exact insert new (earlier H.ih (Compare.smaller old new)
    (conditions (H.oldL.below l) (extendBound H.oldR (withinPrev m))
      (H.newL.below l) (extendBound H.newR (withinPrev m)) H.path (resolve old read)))

def Frame.binder (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (m : Proof Δ (Internal.lower g (.unary .succ j)))
    (read : Proof Δ (access f r g t u i (.unary .pred r) j (.unary .pred t))) :
    Proof Δ (access f p g q v i (.unary .pred p) j (.unary .pred q)) := by
  have old := deeper H.oldL.fits H.oldR l m
  have new := deeper H.newL.fits H.newR l m
  exact insert new (earlier H.ih (Compare.smaller old new)
    (conditions (H.oldL.bind l) (prevAllowance (extendBound H.oldR m))
      (H.newL.bind l) (prevAllowance (extendBound H.newR m))
      (H.path.bind H.oldL H.newL l) (resolve old read)))
end Pass
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
