import TimeTravelZF.MatchBoolean

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

structure Bind (Δ : List (Formula n)) (s t : Program 2) (z : Params (Term n)) (a : Term n) where
  fst : Proof Δ (.eq (z.lhs s t (existsCode a)) (existsCode (z.down.lhs s t a)))
  snd : Proof Δ (.eq (z.rhs s t (existsCode a)) (existsCode (z.down.rhs s t a)))

def bindEq (h : Info Δ s t z (existsCode a)) : Bind Δ s t z a := by
  have f := Rename.atExists s a z.fuel z.u h.u.fits
  have g := Rename.atExists t a z.fuel z.v h.v.fits
  exact ⟨(mapThree .ifZero (.refl z.flag) f g).eqTrans (pickTag 4 _ _ _),
    (mapThree .ifZero (.refl z.flag) g f).eqTrans (pickTag 4 _ _ _)⟩

def deeper (h : Info Δ s t z (existsCode a)) :
    Proof Δ (.eq z.down.level (.unary .succ z.level)) := by
  have e := bindEq h
  have room := roomChange h.room e.fst e.snd
  have lt := extendBound room.fit (Compare.smaller (bodySmaller _ _) (bodySmaller _ _))
  have live := positiveOf (extendBound lt (incBound (fitOfGap (zeroAdd _))))
  exact Rename.descendDepth h.room.cap live

def bindChild (h : Info Δ s t z (existsCode a)) : Info Δ s t z.down a := by
  have e := bindEq h
  have room := (roomChange h.room e.fst e.snd).binder
  have lt := bodySmaller (Δ := Δ) (.numeral 4) a
  have d := deeper h
  exact ⟨existsScope h.src,existsScope (fitMove e.fst h.left),existsScope (fitMove e.snd h.right),
    h.u.bind lt,h.v.bind lt,
    (h.u.deeper lt).eqTrans ((mapOne .succ h.du).eqTrans d.symmEq),
    (h.v.deeper lt).eqTrans ((mapOne .succ h.dv).eqTrans d.symmEq),h.head,
    ⟨⟨room.cap,.refl _,.refl _⟩,room.fit⟩⟩

def bind (paths : Compare.BinderPaths q) (h : Info Δ s t z (existsCode a))
    (prev : Proof Δ (goal q s t z.down a)) : Proof Δ (goal q s t z (existsCode a)) := by
  have e := bindEq h
  have room := roomChange h.room e.fst e.snd
  refine validChange e.fst e.snd (Compare.binderStep paths room (fitMove e.fst h.left)
    (fitMove e.snd h.right) ?_)
  intro child
  exact transport (.refl _) (mapTwo .nodeCode (Compare.sameEq child.left.symmEq child.right.symmEq)
    (.refl _)) prev

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
