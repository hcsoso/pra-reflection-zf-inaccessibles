import TimeTravelZF.TripAgreementRenameTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
structure Rule (op : Program 2) (k u v : Term n) where
  slot : ∀ {Γ : List (Formula n)} {r t i j : Term n},
    Proof Γ (.eq (Rename.depth u r) (Rename.depth k t)) → Proof Γ (atSlot u r i j) →
    Proof Γ (atSlot v r i (act op k t j))

structure Frame (Δ : List (Formula n)) (op : Program 2) (f r g t z q k u v : Term n) where
  rule : Rule op k u v
  ih : Proof Δ (below op k u v (key f r g t z q))
  target : Proof Δ (.eq (Rename.Target.entry op g t k) z)
  L : Rename.Room Δ f r u
  R : Rename.Room Δ g t k
  out : Proof Δ (Internal.lower q z)
  level : Proof Δ (.eq (Rename.depth u r) (Rename.depth k t))
  old : Proof Δ (ObjectWalk.check f r g t u)

def ready (rule : Rule op k u v) (ih : Proof Δ (below op k u v (key f r g t z q)))
    (h : Proof Δ (conditions op f r g t z q k u)) : Frame Δ op f r g t z q k u v := by
  have A := Proof.conjRight h
  have B := Proof.conjRight (Proof.conjRight A)
  have C := Proof.conjRight (Proof.conjRight B)
  have D := Proof.conjRight C
  exact ⟨rule,ih,.conjLeft h,⟨.conjLeft A,.conjLeft (.conjRight A)⟩,
    ⟨.conjLeft B,.conjLeft (.conjRight B)⟩,.conjLeft C,.conjLeft D,.conjRight D⟩

def premise (target : Proof Δ (.eq (Rename.Target.entry op g t k) z)) (L : Rename.Room Δ f r u)
    (R : Rename.Room Δ g t k) (out : Proof Δ (Internal.lower q z))
    (level : Proof Δ (.eq (Rename.depth u r) (Rename.depth k t))) (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (conditions op f r g t z q k u) :=
  .conjIntro target (.conjIntro L.fits (.conjIntro L.cap (.conjIntro R.fits
    (.conjIntro R.cap (.conjIntro out (.conjIntro level old))))))

variable (H : Frame Δ op f r g t z q k u v)
include H

def Frame.weaken (P : Formula n) : Frame (P :: Δ) op f r g t z q k u v :=
  ⟨H.rule,PRA.under P H.ih,PRA.under P H.target,⟨PRA.under P H.L.fits,PRA.under P H.L.cap⟩,
    ⟨PRA.under P H.R.fits,PRA.under P H.R.cap⟩,PRA.under P H.out,
    PRA.under P H.level,PRA.under P H.old⟩

def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (m : Proof Δ (Internal.lower g (.unary .succ b)))
    (nxt : Proof Δ (Internal.lower z (.unary .succ c)))
    (eq : Proof Δ (.eq (Rename.Target.entry op b t k) c)) (h : Proof Δ (access f r g t u a r b t)) :
    Proof Δ (access f r z q v a r c q) :=
  insert (simple H.L.fits H.out l nxt) (earlier H.ih
    (Compare.smaller (sameLevel H.L.fits l) (simple H.R.fits H.out m nxt))
    (premise eq (H.L.below l) (H.R.below m) (extendBound H.out (withinPrev nxt)) H.level
      (resolve (simple H.L.fits H.R.fits l m) h)))

def Frame.bound (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (m : Proof Δ (Internal.lower g (.unary .succ b)))
    (nxt : Proof Δ (Internal.lower z (.unary .succ c)))
    (eq : Proof Δ (.eq (Rename.Target.entry op b (.unary .pred t) k) c))
    (h : Proof Δ (access f r g t u a (.unary .pred r) b (.unary .pred t))) :
    Proof Δ (access f r z q v a (.unary .pred r) c (.unary .pred q)) :=
  insert (deeper H.L.fits H.out l nxt) (earlier H.ih
    (Compare.smaller (TreeScan.underBinder H.L.fits l) (deeper H.R.fits H.out m nxt))
    (premise eq (H.L.bind l) (H.R.bind m) (prevAllowance (extendBound H.out nxt))
      ((H.L.deeper l).eqTrans ((mapOne .succ H.level).eqTrans (H.R.deeper m).symmEq))
      (resolve (deeper H.L.fits H.R.fits l m) h)))
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
