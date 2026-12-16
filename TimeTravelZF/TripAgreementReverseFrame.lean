import TimeTravelZF.TripAgreementReverseTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Reverse
structure Frame (Δ : List (Formula n)) (f r g t u v : Term n) where
  ih : Proof Δ (below u v (addr f r g t))
  L : Rename.Room Δ f r u
  R : Rename.Room Δ g t v
  depth : Proof Δ (.eq (Rename.depth u r) (Rename.depth v t))
  same : Proof Δ (.eq (board u) (board v))
  left : Proof Δ (.eq (saved u) (caller v))
  right : Proof Δ (.eq (caller u) (saved v))
  old : Proof Δ (ObjectWalk.check f r g t u)

def ready (ih : Proof Δ (below u v (addr f r g t))) (h : Proof Δ (premise f r g t u v)) :
    Frame Δ f r g t u v := by
  have A := Proof.conjRight (Proof.conjRight h)
  have B := Proof.conjRight (Proof.conjRight A)
  have C := Proof.conjRight (Proof.conjRight B)
  have D := Proof.conjRight C
  exact ⟨ih,⟨.conjLeft h,.conjLeft (.conjRight h)⟩,⟨.conjLeft A,.conjLeft (.conjRight A)⟩,
    .conjLeft B,.conjLeft (.conjRight B),.conjLeft C,.conjLeft D,.conjRight D⟩

def assemble (L : Rename.Room Δ f r u) (R : Rename.Room Δ g t v)
    (D : Proof Δ (.eq (Rename.depth u r) (Rename.depth v t)))
    (S : Proof Δ (.eq (board u) (board v))) (X : Proof Δ (.eq (saved u) (caller v)))
    (Y : Proof Δ (.eq (caller u) (saved v))) (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (premise f r g t u v) :=
  .conjIntro L.fits (.conjIntro L.cap (.conjIntro R.fits (.conjIntro R.cap
    (.conjIntro D (.conjIntro S (.conjIntro X (.conjIntro Y old)))))))

variable (H : Frame Δ f r g t u v)
include H

def Frame.weaken (P : Formula n) : Frame (P :: Δ) f r g t u v :=
  ⟨PRA.under P H.ih,⟨PRA.under P H.L.fits,PRA.under P H.L.cap⟩,
    ⟨PRA.under P H.R.fits,PRA.under P H.R.cap⟩,PRA.under P H.depth,
    PRA.under P H.same,PRA.under P H.left,PRA.under P H.right,PRA.under P H.old⟩

def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (m : Proof Δ (Internal.lower g (.unary .succ j)))
    (read : Proof Δ (access f r g t u i r j t)) :
    Proof Δ (access g t f r v j t i r) := by
  have lt := simple H.L.fits H.R.fits l m
  exact insert (simple H.R.fits H.L.fits m l) (earlier H.ih lt
    (assemble (H.L.below l) (H.R.below m) H.depth H.same H.left H.right (resolve lt read)))

def Frame.binder (l : Proof Δ (Internal.lower f (.unary .succ i)))
    (m : Proof Δ (Internal.lower g (.unary .succ j)))
    (read : Proof Δ (access f r g t u i (.unary .pred r) j (.unary .pred t))) :
    Proof Δ (access g t f r v j (.unary .pred t) i (.unary .pred r)) := by
  have lt := deeper H.L.fits H.R.fits l m
  exact insert (deeper H.R.fits H.L.fits m l) (earlier H.ih lt
    (assemble (H.L.bind l) (H.R.bind m)
      ((H.L.deeper l).eqTrans ((mapOne .succ H.depth).eqTrans (H.R.deeper m).symmEq))
      H.same H.left H.right (resolve lt read)))

def Frame.slot (ok : Proof Δ (atSlot u r i j)) : Proof Δ (atSlot v t j i) :=
  changeContext H.same H.depth H.right H.left (Occurrence.flip ok)

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) := .conjLeft (expose H.old)
end Reverse
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
