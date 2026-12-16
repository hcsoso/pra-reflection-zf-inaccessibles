import TimeTravelZF.TripAgreementMixedAtom

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence
open Rename Inputs

def rootAct (op : Program 2) (f b i : Term n) :
    Proof Δ (.eq (act op (Rename.key f b) f i) (.binary op i b)) := by
  have z := (mapTwo (Δ := Δ) .sub (pairFields.left f b) (.refl f)).eqTrans (diffSelf f)
  have e := mapThree (underBinders op) (.refl i) z (pairFields.right f b)
  have free0 := freeSlot op b (fitOfGap (Δ := Δ) (zeroAdd i))
  exact e.eqTrans (free0.eqTrans ((zeroAdd _).eqTrans (mapTwo op (subZero i) (.refl _))))

def rootPair (op : Program 2) (tag : Nat) (lt : tag < 3) (i j b : Term n) :
    Proof Δ (.eq (.binary (Commute.targetRename op) (joinCode tag i j) b)
      (joinCode tag (.binary op i b) (.binary op j b))) :=
  (Commute.launch _ _ _).eqTrans ((Target.atPair op tag lt _ _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (rootAct _ _ _ _) (rootAct _ _ _ _))))

def pairValues (s x y i j f : Term n) :=
  Formula.conj (agrees s (Env.get x i) (Env.get y (fst (tl f))))
    (agrees s (Env.get x j) (Env.get y (snd (tl f))))

def rootValues (op : Program 2) (tag : Nat) (lt : tag < 3)
    (L : Proof Δ (agrees s (Env.get x i) (Env.get y (.binary op i b))))
    (R : Proof Δ (agrees s (Env.get x j) (Env.get y (.binary op j b)))) :
    Proof Δ (pairValues s x y i j (.binary (Commute.targetRename op) (joinCode tag i j) b)) := by
  have e := rootPair (Δ := Δ) op tag lt i j b
  have body := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  have le := (mapOne .leftCode body).eqTrans (pairFields.left _ _)
  have re := (mapOne .rightCode body).eqTrans (pairFields.right _ _)
  exact .conjIntro (transport (.refl _) (mapTwo getDefault (.refl _) le.symmEq) L)
    (transport (.refl _) (mapTwo getDefault (.refl _) re.symmEq) R)

def instantiatePair (tag : Nat) (lt : tag < 3) (old : Proof Δ (Rows.done s g x y))
    (wit : Proof Δ (agrees s a (Env.get y b)))
    (l : Proof Δ (inRange (push b g) i)) (r : Proof Δ (inRange (push b g) j)) :
    Proof Δ (pairValues s (push a x) y i j
      (.binary (Commute.targetRename instantiateIndex) (joinCode tag i j) b)) := by
  have body := Rows.prepend b old wit
  exact rootValues instantiateIndex tag lt
    (transport (.refl _) (instantiatedRead _ _ _) (Rows.recovered body l))
    (transport (.refl _) (instantiatedRead _ _ _) (Rows.recovered body r))

def liftPair (tag : Nat) (lt : tag < 3) (a b : Term n) (old : Proof Δ (Rows.done s g x y))
    (l : Proof Δ (inRange g i)) (r : Proof Δ (inRange g j)) :
    Proof Δ (pairValues s x (push a y) i j
      (.binary (Commute.targetRename liftIndex) (joinCode tag i j) b)) :=
  rootValues liftIndex tag lt
    (transport (.refl _) (liftedRead _ _ _ _) (Rows.recovered old l))
    (transport (.refl _) (liftedRead _ _ _ _) (Rows.recovered old r))
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
