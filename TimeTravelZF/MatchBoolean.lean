import TimeTravelZF.MatchState

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

def fitMove {d : Term n} (e : Proof Δ (.eq a b)) (h : Proof Δ (fitsAt d a)) :
    Proof Δ (fitsAt d b) := liveEq (mapTwo scopedZF (.refl _) e) h

structure Neg (Δ : List (Formula n)) (s t : Program 2) (z : Params (Term n)) (a : Term n) where
  fst : Proof Δ (.eq (z.lhs s t (negCode a)) (negCode (z.turn.rhs s t a)))
  snd : Proof Δ (.eq (z.rhs s t (negCode a)) (negCode (z.turn.lhs s t a)))

def negEq (h : Info Δ s t z (negCode a)) : Neg Δ s t z a := by
  have f := Rename.atNeg s a z.fuel z.u h.u.fits
  have g := Rename.atNeg t a z.fuel z.v h.v.fits
  exact ⟨(mapThree .ifZero (.refl z.flag) f g).eqTrans ((pickTag 2 _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (flip z.flag _ _).symmEq)),
    (mapThree .ifZero (.refl z.flag) g f).eqTrans ((pickTag 2 _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (flip z.flag _ _).symmEq))⟩

def negChild (h : Info Δ s t z (negCode a)) : Info Δ s t z.turn a := by
  have e := negEq h
  have room := roomChange h.room e.fst e.snd
  exact ⟨liveEq (negScope _ _) h.src,liveEq (negScope _ _) (fitMove e.snd h.right),
    liveEq (negScope _ _) (fitMove e.fst h.left),
    h.u.below (bodySmaller _ _),h.v.below (bodySmaller _ _),h.du,h.dv,h.head,
    room.child (Compare.reversed (bodySmaller _ _) (bodySmaller _ _))⟩

def neg (paths : Compare.Paths q) (h : Info Δ s t z (negCode a))
    (prev : Proof Δ (goal q s t z.turn a)) : Proof Δ (goal q s t z (negCode a)) := by
  have e := negEq h
  exact validChange e.fst e.snd
    (Compare.negStep paths (roomChange h.room e.fst e.snd) (fun _ => prev))

structure Join (Δ : List (Formula n)) (s t : Program 2) (z : Params (Term n)) (a b : Term n) where
  fst : Proof Δ (.eq (z.lhs s t (sourceJoin a b)) (sourceJoin (z.lhs s t a) (z.lhs s t b)))
  snd : Proof Δ (.eq (z.rhs s t (sourceJoin a b)) (sourceJoin (z.rhs s t a) (z.rhs s t b)))

def joinEq (h : Info Δ s t z (sourceJoin a b)) : Join Δ s t z a b := by
  have f := Rename.atJoin s a b z.fuel z.u h.u.fits
  have g := Rename.atJoin t a b z.fuel z.v h.v.fits
  exact ⟨(mapThree .ifZero (.refl z.flag) f g).eqTrans (pickJoin 3 _ _ _ _ _),
    (mapThree .ifZero (.refl z.flag) g f).eqTrans (pickJoin 3 _ _ _ _ _)⟩

def children (h : Info Δ s t z (sourceJoin a b)) : Info Δ s t z a × Info Δ s t z b := by
  have e := joinEq h
  have room := roomChange h.room e.fst e.snd
  have src := joinScope h.src
  have left := joinScope (fitMove e.fst h.left)
  have right := joinScope (fitMove e.snd h.right)
  have l := leftSmaller (Δ := Δ) (.numeral 3) a b
  have r := rightSmaller (Δ := Δ) (.numeral 3) a b
  exact ⟨⟨.conjLeft src,.conjLeft left,.conjLeft right,h.u.below l,h.v.below l,h.du,h.dv,h.head,
    room.child (Compare.smaller (leftSmaller _ _ _) (leftSmaller _ _ _))⟩,
    ⟨.conjRight src,.conjRight left,.conjRight right,h.u.below r,h.v.below r,h.du,h.dv,h.head,
    room.child (Compare.smaller (rightSmaller _ _ _) (rightSmaller _ _ _))⟩⟩

def join (paths : Compare.Paths q) (h : Info Δ s t z (sourceJoin a b))
    (left : Proof Δ (goal q s t z a)) (right : Proof Δ (goal q s t z b)) :
    Proof Δ (goal q s t z (sourceJoin a b)) := by
  have e := joinEq h
  exact validChange e.fst e.snd
    (Compare.joinStep paths (roomChange h.room e.fst e.snd) (fun _ => left) (fun _ => right))

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
