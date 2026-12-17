import TimeTravelZF.TripAgreementRestoreInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace SlotMap
variable {op : Program 2}

open Joint (mask)
def retag (em : Proof Δ (.eq m t)) (ed : Proof Δ (.eq d r)) (eb : Proof Δ (.eq b a))
    (old : Proof Δ (reads op m d b x y)) : Proof Δ (reads op t r a x y) :=
  (mapTwo (Inputs.check (test op)) (mapOne .succ em.symmEq)
    (mapTwo .pairCode (mapTwo .pairCode ed.symmEq eb.symmEq) (.refl _))).eqTrans old

def recode (em : Proof Δ (.eq m t)) (ed : Proof Δ (.eq d r)) (eb : Proof Δ (.eq b a))
    (old : Proof Δ (aligned op m d b x y)) : Proof Δ (aligned op t r a x y) :=
  .conjIntro (retag em ed eb (.conjLeft old)) (retag em ed eb (.conjRight old))

def move (ex : Proof Δ (.eq x u)) (ey : Proof Δ (.eq y v))
    (old : Proof Δ (aligned op m d b x y)) : Proof Δ (aligned op m d b u v) :=
  .conjIntro (change ex ey (.conjLeft old))
    (change (mapTwo (Lists.transform (.proj 1)) ex (.refl .one))
      (mapTwo (Lists.transform (.proj 1)) ey (.refl .one)) (.conjRight old))

/-- The same orientation serves both operations. x evaluates the original
formula and y evaluates its image. Numerical slots remain unchanged. -/
def frames (op : Program 2) (k r x y : Term n) :=
  Formula.conj (.eq (Env.nums x) (Env.nums y))
    (aligned op (fst k) (Rename.depth k r) (snd k) (Env.obj x) (Env.obj y))

def root (g : Term n) (old : Proof Δ (aligned op g .zero b x y)) :
    Proof Δ (aligned op (fst (pair g b)) (Rename.depth (pair g b) g) (snd (pair g b)) x y) :=
  recode (pairFields.left _ _).symmEq
    ((mapTwo .sub (pairFields.left _ _) (.refl g)).eqTrans (diffSelf g)).symmEq
    (pairFields.right _ _).symmEq old

def atLift (g y a : Term n) :
    Proof Δ (frames liftIndex (pair g .zero) g y (Env.extended false y a)) := by
  have e := Env.extendEq (Δ := Δ) false y a
  exact .conjIntro (Proof.conjRight e).symmEq
    (root g (move (.refl _) (Proof.conjLeft e).symmEq (lifting _ _ _ _)))

def atInstance (g : Term n) (live : Proof Δ (inRange (Env.obj y) b)) :
    Proof Δ (frames instantiateIndex (pair g b) g
      (Env.extended false y (.binary objectAt y b)) y) := by
  have e := Env.extendEq (Δ := Δ) false y (.binary objectAt y b)
  have ex := (Proof.conjLeft e).eqTrans (mapTwo .nodeCode (Env.objectEq _ _) (.refl _))
  exact .conjIntro (.conjRight e) (root g (move ex.symmEq (.refl _) (opening g live)))

def underNumber (a : Term n) (old : Proof Δ (frames op k r x y)) :
    Proof Δ (frames op k r (Env.extended true x a) (Env.extended true y a)) := by
  have l := Env.extendEq (Δ := Δ) true x a
  have h := Env.extendEq (Δ := Δ) true y a
  exact .conjIntro ((Proof.conjRight l).eqTrans ((mapTwo .nodeCode (.refl a) (.conjLeft old)).eqTrans
    (Proof.conjRight h).symmEq)) (move (Proof.conjLeft l).symmEq (Proof.conjLeft h).symmEq (.conjRight old))

def underObject (a : Term n) (room : Rename.Room Δ g r k)
    (lt : Proof Δ (Internal.lower g (.unary .succ f))) (old : Proof Δ (frames op k r x y)) :
    Proof Δ (frames op k (.unary .pred r) (Env.extended false x a) (Env.extended false y a)) := by
  have l := Env.extendEq (Δ := Δ) false x a
  have h := Env.extendEq (Δ := Δ) false y a
  exact .conjIntro ((Proof.conjRight l).eqTrans ((Proof.conjLeft old).eqTrans (Proof.conjRight h).symmEq))
    (move (Proof.conjLeft l).symmEq (Proof.conjLeft h).symmEq
      (recode (.refl _) (room.deeper lt).symmEq (.refl _) (object a (.conjRight old))))

def restoreInstance (live : Proof Δ (inRange (Env.obj y) b))
    (old : Proof Δ (Joint.valid f (Inst.result g b) s x (Env.obj y))) :
    Proof Δ (Joint.valid f g s x (Env.obj (Env.extended false y (.binary objectAt y b)))) :=
  Restore.joint (Rename.initial g b) (Commute.launch instantiateIndex g b).symmEq
    (.conjRight (atInstance g live)) old

end SlotMap
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
