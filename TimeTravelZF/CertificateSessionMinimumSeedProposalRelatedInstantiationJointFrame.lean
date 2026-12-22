import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationJointTest

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open ObjectWalk Occurrence Inputs
set_option maxRecDepth 6500
set_option maxHeartbeats 800000
namespace Transport
variable (op : Program 3)

structure Frame (Δ : List (Formula n)) (p f r g t z q k u : Term n) where
  ih : Proof Δ ((below op) k u (index f p f r g t z q))
  target : Proof Δ (.eq (D op (snd k) z (Rename.depth k p)) g)
  numberRoom : Rename.Room Δ f p k
  lfit : Proof Δ (Internal.lower r f)
  rfit : Proof Δ (Internal.lower t g)
  out : Proof Δ (Internal.lower q z)
  old : Proof Δ (ObjectWalk.check f r g t u)

def ready (ih : Proof Δ ((below op) k u (index a p f r g t z q)))
    (h : Proof Δ ((conditions op) a p f r g t z q k u)) : Frame op Δ p f r g t z q k u := by
  have A := h.conjRight
  have B := A.conjRight
  have C := B.conjRight.conjRight
  have e := mapTwo .pairCode (mapTwo .pairCode h.conjLeft.symmEq (.refl p)) (.refl (Restore.key f r g t z q))
  exact ⟨(mapTwo (Inputs.check (test op)) e (.refl _)).eqTrans ih,A.conjLeft,⟨B.conjLeft,B.conjRight.conjLeft⟩,
    C.conjLeft,C.conjRight.conjLeft,C.conjRight.conjRight.conjLeft,C.conjRight.conjRight.conjRight⟩

def premise (target : Proof Δ (.eq (D op (snd k) z (Rename.depth k p)) g))
    (num : Rename.Room Δ f p k) (L : Proof Δ (Internal.lower r f))
    (R : Proof Δ (Internal.lower t g)) (out : Proof Δ (Internal.lower q z))
    (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ ((conditions op) f p f r g t z q k u) :=
  .conjIntro (.refl _) (.conjIntro target (.conjIntro num.fits (.conjIntro num.cap
    (.conjIntro L (.conjIntro R (.conjIntro out old))))))

variable {op}
variable (H : Frame op Δ p f r g t z q k u)
include H

def Frame.weaken (P : Formula n) : Frame op (P :: Δ) p f r g t z q k u :=
  ⟨PRA.under P H.ih,PRA.under P H.target,⟨PRA.under P H.numberRoom.fits,PRA.under P H.numberRoom.cap⟩,
    PRA.under P H.lfit,PRA.under P H.rfit,PRA.under P H.out,PRA.under P H.old⟩

def Frame.tag : Proof Δ (.eq (hd f) (hd g)) := (expose H.old).conjLeft

def Frame.child (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (m : Proof Δ (Internal.lower g (.unary .succ b)))
    (nxt : Proof Δ (Internal.lower z (.unary .succ c)))
    (eq : Proof Δ (.eq (D op (snd k) c (Rename.depth k p)) b)) (h : Proof Δ (access f r g t u a r b t)) :
    Proof Δ (access f r z q u a r c q) :=
  insert (simple H.lfit H.out l nxt) (earlier op H.ih
    (Compare.smaller (sameLevel H.numberRoom.fits l)
      (Compare.smaller (sameLevel H.lfit l) (simple H.rfit H.out m nxt)))
    (premise op eq (H.numberRoom.below l) (extendBound H.lfit (withinPrev l))
      (extendBound H.rfit (withinPrev m)) (extendBound H.out (withinPrev nxt))
      (resolve (simple H.lfit H.rfit l m) h)))

def Frame.objectChild (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (m : Proof Δ (Internal.lower g (.unary .succ b)))
    (nxt : Proof Δ (Internal.lower z (.unary .succ c)))
    (eq : Proof Δ (.eq (D op (snd k) c (Rename.depth k p)) b))
    (h : Proof Δ (access f r g t u a (.unary .pred r) b (.unary .pred t))) :
    Proof Δ (access f r z q u a (.unary .pred r) c (.unary .pred q)) :=
  insert (deeper H.lfit H.out l nxt) (earlier op H.ih
    (Compare.smaller (sameLevel H.numberRoom.fits l)
      (Compare.smaller (TreeScan.underBinder H.lfit l) (deeper H.rfit H.out m nxt)))
    (premise op eq (H.numberRoom.below l) (prevAllowance (extendBound H.lfit l))
      (prevAllowance (extendBound H.rfit m)) (prevAllowance (extendBound H.out nxt))
      (resolve (deeper H.lfit H.rfit l m) h)))

def Frame.numberChild (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (m : Proof Δ (Internal.lower g (.unary .succ b)))
    (nxt : Proof Δ (Internal.lower z (.unary .succ c)))
    (eq : Proof Δ (.eq (D op (snd k) c (.unary .succ (Rename.depth k p))) b)) (h : Proof Δ (access f r g t u a r b t)) :
    Proof Δ (access f r z q u a r c q) :=
  insert (simple H.lfit H.out l nxt) (earlier op H.ih
    (Compare.smaller (TreeScan.underBinder H.numberRoom.fits l)
      (Compare.smaller (sameLevel H.lfit l) (simple H.rfit H.out m nxt)))
    (premise op ((mapThree _ (.refl c) (H.numberRoom.deeper l) (.refl (snd k))).eqTrans eq) (H.numberRoom.bind l)
      (extendBound H.lfit (withinPrev l)) (extendBound H.rfit (withinPrev m))
      (extendBound H.out (withinPrev nxt)) (resolve (simple H.lfit H.rfit l m) h)))

end Transport
end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
