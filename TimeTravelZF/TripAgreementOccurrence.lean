import TimeTravelZF.TripAgreementReindex

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence
open Inputs Rename

def index (i d : Term n) := Term.binary .sub i d

/-- Bound references compare literally. Free references compare the two
board points obtained after dropping the enclosing object binders. -/
def matchesAt (s d x y i j : Term n) :=
  Formula.conj (.imp (upper i d) (.eq j i))
    (.imp (Internal.lower i d) (.conj (Internal.lower j d)
      (agrees s (Env.get x (index i d)) (Env.get y (index j d)))))

def covered (g d i : Term n) :=
  Formula.imp (Internal.lower i d) (inRange g (index i d))

def identity (ok : Proof Δ (Rows.done s g x y)) (fit : Proof Δ (covered g d i)) :
    Proof Δ (matchesAt s d x y i i) :=
  .conjIntro (.impIntro (.refl _)) (.impIntro (.conjIntro assumeEq
    (Rows.recovered (PRA.under _ ok) (.impElim (PRA.under _ fit) assumeEq))))

def transport (ex : Proof Δ (.eq x a)) (ey : Proof Δ (.eq y b))
    (h : Proof Δ (agrees s x y)) : Proof Δ (agrees s a b) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ ex) (.conjLeft h))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ ey) (.conjLeft (.conjRight h)))
      (.conjIntro
        ((mapTwo Lists.member (.refl _) (mapTwo .pairCode ex.symmEq ey.symmEq)).eqTrans
          (.conjLeft (.conjRight (.conjRight h))))
        ((mapTwo Lists.member (.refl _) (mapTwo .pairCode ey.symmEq ex.symmEq)).eqTrans
          (.conjRight (.conjRight (.conjRight h))))))

def renameAt (op : Program 2) (d b i : Term n) := Term.ternary (underBinders op) i d b

def free (op : Program 2) (b : Term n) (hi : Proof Δ (Internal.lower i d)) :
    Proof Δ (.conj (Internal.lower (renameAt op d b i) d)
      (.eq (index (renameAt op d b i) d) (.binary op (index i d) b))) := by
  have e := freeSlot op b hi
  exact .conjIntro (fitOfGap e.symmEq) ((mapTwo .sub e (.refl _)).eqTrans (cancelFirst _ _))

def incompatible (lo : Proof Δ (Internal.lower i d)) (hi : Proof Δ (upper i d)) :
    Proof Δ .falsum := by
  have a := (mapTwo .sub hi.symmEq (.refl i)).eqTrans (cancelFirst _ _)
  have b := (mapTwo .sub (.refl d) lo.symmEq).eqTrans (subBound _ _)
  exact .impElim (.succNotZero _) (a.symmEq.eqTrans b)

def flip (ok : Proof Δ (matchesAt s d x y i j)) : Proof Δ (matchesAt s d y x j i) := by
  refine casesOf (P := Internal.lower i d) (Q := upper i d) (Internal.compare i d) ?_ ?_
  · have h := Proof.impElim (.conjRight (PRA.under (Internal.lower i d) ok)) assumeEq
    have a := Proof.conjRight h
    have rev : Proof (Internal.lower i d :: Δ)
        (agrees s (Env.get y (index j d)) (Env.get x (index i d))) :=
      .conjIntro (.conjLeft (.conjRight a)) (.conjIntro (.conjLeft a)
        (.conjIntro (.conjRight (.conjRight (.conjRight a))) (.conjLeft (.conjRight (.conjRight a)))))
    refine .conjIntro (.impIntro ?_) (.impIntro (.conjIntro (PRA.under _ (Proof.logical (.premise .zero)))
      (PRA.under _ rev)))
    exact .absurd (incompatible (PRA.under _ (.conjLeft h)) assumeEq)
  · have e := Proof.impElim (.conjLeft (PRA.under (upper i d) ok)) assumeEq
    refine .conjIntro (.impIntro (PRA.under _ e.symmEq)) (.impIntro ?_)
    exact .absurd (incompatible (replaceBound (PRA.under _ e) (.refl _) assumeEq)
      (PRA.under _ (Proof.logical (.premise .zero))))
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
