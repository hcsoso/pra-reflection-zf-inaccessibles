import TimeTravelZF.TripAgreementAtom

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence
open Rename

def singleAt (tag : Nat) (e : Proof Δ (.eq f (tagTerm tag j)))
    (ok : Proof Δ (matchesAt s d x y i j)) :
    Proof Δ (matchesAt s d x y i (tl f)) :=
  changeIndex ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)) ok

def openedRoof (ok : Proof Δ (matchesAt s (.unary .succ (depth k r)) x y i a))
    (wit : Proof Δ (agrees s w (Env.get y (snd k)))) :
    Proof Δ (matchesAt s (depth k r) (push w x) y i
      (tl (Target.entry instantiateIndex (tagTerm 3 a) r k))) :=
  singleAt 3 (Target.atRoof _ _ _ _) (openInstance ok wit)

def openedBank (ok : Proof Δ (matchesAt s (.unary .succ (depth k r)) x y i a))
    (wit : Proof Δ (agrees s w (Env.get y (snd k)))) :
    Proof Δ (matchesAt s (depth k r) (push w x) y i
      (tl (Target.entry instantiateIndex (tagTerm 4 a) r k))) :=
  singleAt 4 (Target.atBank _ _ _ _) (openInstance ok wit)

def rowAt (s d x y i m f : Term n) :=
  Formula.conj (.eq (fst (tl f)) m) (matchesAt s d x y i (snd (tl f)))

def rowField (op : Program 2) (m : Term n)
    (ok : Proof Δ (matchesAt s (depth k r) x y i (act op k r a))) :
    Proof Δ (rowAt s (depth k r) x y i m (Target.entry op (joinCode 5 m a) r k)) := by
  have e := Target.atRow (Δ := Δ) op m a r k
  have body := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  exact .conjIntro ((mapOne .leftCode body).eqTrans (pairFields.left _ _))
    (changeIndex ((mapOne .rightCode body).eqTrans (pairFields.right _ _)) ok)

def openedRow (m : Term n) (ok : Proof Δ (matchesAt s (.unary .succ (depth k r)) x y i a))
    (wit : Proof Δ (agrees s w (Env.get y (snd k)))) :
    Proof Δ (rowAt s (depth k r) (push w x) y i m
      (Target.entry instantiateIndex (joinCode 5 m a) r k)) :=
  rowField instantiateIndex m (openInstance ok wit)

def liftedRow (m w : Term n) (ok : Proof Δ (matchesAt s (depth k r) x y i a)) :
    Proof Δ (rowAt s (depth k r) x (push w y) i m
      (Target.entry liftIndex (joinCode 5 m a) r k)) :=
  rowField liftIndex m (liftRight _ _ ok)

def numeric (op : Program 2) (m b : Term n) :
    Proof Δ (.conj (.eq (.binary (Commute.targetRename op) (tagTerm 6 m) b) (tagTerm 6 m))
      (.eq (.binary (Commute.targetRename op) (tagTerm 7 m) b) (tagTerm 7 m))) :=
  .conjIntro ((Commute.launch _ _ _).eqTrans (Target.atNumEq _ _ _ _))
    ((Commute.launch _ _ _).eqTrans (Target.atLt _ _ _ _))
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
